from check import F, load, replay
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
gap=load("gap21_440.json")
assert (gap['theta'],gap['start'],gap['end'])==(F('.44'),F('.11'),F('.60'))
assert F(load("p21.json")['U'])==F('167.64162241')
assert load("cert21.json")['upper'][-1][0]==F('.7915')
replay(21,"cert21.json","gap21_440.json")
