#!/bin/bash
# Показать логины сотрудников и при желании задать новый пароль. Запускать под root на сервере.
cd /opt/biblio || { echo "Нет папки /opt/biblio"; exit 1; }
PY=python3; [ -x venv/bin/python ] && PY=venv/bin/python
echo "Сотрудники библиотеки:"
$PY - <<'ПИТОН'
import sqlite3
c=sqlite3.connect("biblio.db")
for л,и,р,т,а in c.execute("SELECT логин,имя,роль,totp,активен FROM пользователи WHERE роль IN ('владелец','админ','библиотекарь','помощник') ORDER BY роль,имя"):
    print(f"  логин: {л or '(нет)':<20} {и}  [{р}]"+("  + код из приложения" if т else "")+("" if а else "  (отключён)"))
ПИТОН
echo
read -r -p "Чей пароль поменять? Введите логин (или просто Enter, чтобы выйти): " L </dev/tty
[ -z "$L" ] && { echo "Ничего не менял."; exit 0; }
read -r -s -p "Новый пароль (не меньше 8 знаков, на экране не видно): " P1 </dev/tty; echo
read -r -s -p "Ещё раз: " P2 </dev/tty; echo
[ "$P1" = "$P2" ] || { echo "Пароли не совпали. Ничего не менял."; exit 1; }
[ ${#P1} -ge 8 ] || { echo "Короче 8 знаков. Ничего не менял."; exit 1; }
U_LOGIN="$L" U_PASS="$P1" $PY - <<'ПИТОН'
import os,sqlite3,личность
л=os.environ["U_LOGIN"]; c=sqlite3.connect("biblio.db",timeout=10)
н=c.execute("UPDATE пользователи SET пароль=? WHERE логин=? AND роль IN ('владелец','админ','библиотекарь','помощник')",(личность.хеш_пароля(os.environ["U_PASS"]),л)).rowcount
c.commit()
print("ГОТОВО: пароль для «"+л+"» сменён. Стойку и другие входы это не выкидывает." if н else "Такого сотрудника нет. Ничего не менял.")
ПИТОН
