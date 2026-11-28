module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2334

private def images : List Nat := [
  0x8cc04b3e876ad02b4404a3e476ad02012f0119cc9a5759c404b3e876ad023540285e4d7a54404404a3e476ad0214c06b46897b544202b01224a79db7adc8074d2b19e2cbc0807552b19e6cb44049a6a35b5c6012f01225479dab001b211a0eaa565044049a6a35b5c6002342312e9ac67b8aae0118a89e69048c285d6d2a6ae00aae0118a89e69122ee0118a89e7585c807552b19e6c012f211a0eaa56db548074d2b19e2c012f21228a89ded012f0119cc9a6ab3340295e8f8a544150c065a714956e0548074d2b19e2c12c06acec98bd84010468deb35b5c8128048cec9ab5c610144a45e93b6f20184054ab1795a8008c0652714956e5088075a7549e2c010c285ead5a66e120047de919ad86010c275a755a62c010487dead5ce06010469d6eb6be080008074d2b19e2c200487dead5ce06010468cecbab5c812080652f389dea01102856eb69df2008065ce898bd84010c2756eb9a62c200487d6cd9ae06122f2200d472d9101277408d4645cb012ae119968a66b8bc04a5e634ad869c4047dea34ad86abc0495e234ad8693c04a5e234ad867c404a5e634ad86101f74114ca4e2799af0100946254f03c04956234ad8604446a5e655b5c804c468dea55b5c8202f33091453e0db4004955e34ad867d40495e234ad86ac00495de34ad86202f130912535d4122f4200ce9ad91bc48064aa919dea01276408caa3d91122f2200ce8ad94012778204aa30ce1225551010b38cc74c80652e919e2a122f230090ab54fb9a134080ea308a04cc2752eb2a62c0448064aa919dea1228c0115279e37122f23008eab5509c480652e919dea122f2200d48ad8f01234408d2bbd8b855237de440198b]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93360 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 1, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93361 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 1, 0, 1, 1, 4, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93362 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 1, 0, 1, 1, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93363 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 1, 1, 4, 6, 4, 1] 7 95 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93364 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 4, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93365 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 3, 1, 0, 1, 1, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93366 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 3, 1, 0, 1, 1, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93367 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 1, 1, 4, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93368 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 3, 1, 0, 1, 1, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93369 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 3, 1, 0, 1, 1, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93370 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 3, 1, 0, 1, 1, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93371 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 3, 1, 0, 1, 1, 4, 6, 4, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93372 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 1, 0, 1, 1, 4, 6, 4, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93373 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 1, 0, 1, 1, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93374 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 3, 1, 0, 1, 1, 4, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93375 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 3, 1, 0, 1, 1, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93376 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 1, 0, 1, 1, 4, 6, 4, 1] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93377 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 1, 4, 6, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93378 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 1, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93379 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 1, 0, 1, 1, 4, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93380 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 1, 0, 1, 1, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93381 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 1, 1, 4, 6, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93382 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 4, 1, 0, 1, 1, 4, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93383 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 4, 1, 0, 1, 1, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93384 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 1, 0, 1, 1, 4, 6, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93385 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 1, 0, 1, 1, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93386 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 1, 4, 6, 4, 1] 7 94 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93387 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 4, 6, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93388 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93389 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 4, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93390 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (44, 0x200b5a3c1ce47839d0e85be1a0b1c2c1bf0583358c8738160e1628307c183af03075d060eb80c1d64183ad03075b14183c0c1d7c5060e830acd0615980c2b2418565830aca0615900c2b181856389866d06155c0c2ab440f330705ca0c00b20c2ae42c61c04858c0615700c2ad41855b830ab6040b3a0816340c2ce800666)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93391 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (36, 0x440dfa8819b90c39b9d86fe3b0e0282193cfc55a1f8ab13f15667e2ac8fc5581f8aaf3d1a8e7a3524f46a41e8d4c3d1a9c7a3534f46a59e8d4a390e14761c08dc60d9b8c1c390e126e3068d0600191e693100b45e172cb4327150738290b3c4e18b4942ce91059e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93392 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (28, 0x571c52bc83ad78b88b5864e4d35f6d342c59bae932032a5d1812c60279828593050b15e1c52bc2c95746232d063657164ab06bed5cb88aa002e52188ea218d938623270c094d188e94027920327230bc4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93393 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93394 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93395 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93396 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93397 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93398 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (52, 0x7b20eef6c349d45d5461c9c90a28f21451a4a4c5c9498a90a28b2145123e5a2bc49578c19f6e6eed5c46e5c583346c1bc2e6eeb608716c483c86c1be0e6eee5c46edc303726c1be50ade820871640830e6c1bdef94525f28a43c498778930cfeddb1f28a53dbd04789310e6eeedc46ed37039f6c1c48ec44c1d9cc83a97a673776ee23729b81cf360e19737766e23725b81ceb60e20)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93399 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] 3 1 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (18, 0x27c55ed11aa4a23547446a8688d51511aa0a2352b446a5288d49d018cc9c32a73e59fe70ca84d91f4711bb93004ba583204a0c37)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2334
