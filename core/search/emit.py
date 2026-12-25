from design import *


def write(name):
    cfg = json.loads(Path(name + ".json").read_text())
    assert not cfg.get("extra_cuts")
    compact_classes()
    m, f, h = build(cfg, group)
    z = np.load(name + ".npy")
    print("start", f.f0 - z @ f.b)
    z = improve(f, h, z, int(os.getenv("REPAIR", 3)), 1e-14)
    np.save(name + "pol.npy", z)
    tocert(cfg, m, f, z, Path(name + ".cert.json.gz"), bits=48)


if __name__ == "__main__":
    write(sys.argv[1])
