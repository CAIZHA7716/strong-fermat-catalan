from limits import *
import limits,check_local as other
other.checks=other.rows=0
limits.joint=other.collect
l36()
b60()
for x in other.calls:other.check(*x)
print('PASS: calls and individual inputs',sum(other.calls.values()),len(other.calls))
print('intervals and scalar tests',other.rows,other.checks)

