module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0186

private def images : List Nat := [
  0x12012341ab2bef40188254aef6d60800886652295cece0104c33a6b4c6f40104a4522f3cecc0104a449ed3c6f41008a652277de4830050449a55d6ce008c4652297de4a10088549e76d6d05080c23a693c6f4018445522f4cecc01046442ad5cece00082442ad5cdc60004033a6b4c5840104675a6b4c68c0013361006129f100004645233be4a0104895ded3c68a0100c5522f38d3350980242a9bbe46201ca656678d9022018ab4e277d1020104e342ad5a67630202451a57ceca10106855a55cece0089033aa95b6f2230165522f38d332018eb4d235d6060104c5522f3a67620182552277de4801142442edacdc69d53661006129f112900342edacdc470090b55235b6460094023a69ab6060100e8552b19e6c3005095da55a6ae008c465a698be8a00904551e78cecc04d3461006129f1a4ae2435e78a8806101674d2b19e340100c74d2b19e340114244aef6d606011c6856eb6c90234a00232e9abd42aa67771002341ab2380c55a7138d350184465a714aeaeb267571002341ab02882342f56be480284475a7549e2c01882552f17b648010c244aed7c68a201ccb4d233c68a008c475a6b4c68c0104685aad5a66e00944652274cece03886122576aeb00088675a695b6b012a80342ed9a5c4bcd3571002341ab00900232919adc650ac023a69ab60601a00232a99bd4200940342ad9a5c40090033aab9c584000447526b49e2cacd3661006129f100044652274ae6e000c012a4f8a5840013371002341ab201861224fbaeb02014244aef6d6069d6376100233969008c4552f17b6480008244aaf6ae06b4e356100233969bce3561002339690008233ab35b6080088665a714aeae00233610023396900006835634b8800000d820403396500002435e78a880a46f251006121af0184454aefab60801002442ad9adc60104a451e78cecc00040332698bd441008675aab9a62c2004665a299aeaebd5f36a04601151008c4442adbbe4a02882442edacdc6ace3651006121af00904652f389deabce3451006121af0118244aefaae0603082342abbbe48b4e3451006121af008c4552ef8a66c8d67651006121af02044551e78cecc100d044aef69575b567151006121af0567151006121af0184465a698be8a2018244aefaae0620142442edacdc60114233ad3ab6089de3451006121af00082442ad9adc61224033aebac58401182342abbbe480467451006121af2014233ad3ab60840a4033aebac58420182342abbbe4804e3451006121af0008233a6bab608000446526989deab467451006121af00044551e78a66c0023251006121af0104a65a6989df4]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7440 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7441 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7442 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7443 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7444 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7445 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7446 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7447 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7448 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 8 254 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7449 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 4 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7450 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7451 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 4, 2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7452 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7453 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7454 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7455 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7456 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7457 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7458 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7459 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 6, 2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7460 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 6, 2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7461 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7462 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7463 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7464 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 8 158 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7465 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7466 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7467 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (25, 0x110ee0201168402b64753249016aa2028203a99347c4588ea64a1a01a6303d6c5c62c03b5181505e6265030416b6879b3d0d04461603682009d03b5170502780600880c010801a78)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7468 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (38, 0x7556c0eaad91d55b48c49d11493b2120fe0b00be821740e556d9f168f3955905ee3a8cd5799896dd3d603a3e5a28e8d779caac93635a01a09ac341360682670d04da1a09a0cd5791a9b363355e8485c20c506f17b8e92d35ea1a09a4341350682662a1bce52e3a09c187920e23)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7469 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (4, 0x201588405a192c6a7a40000)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7470 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (4, 0x53f114a27e71382e6a6005c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7471 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (2, 0x15bc45aaf889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7472 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7473 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (26, 0x8046c100aea6863dacce8c599d1930304f6060a0c0c1447c4e02f30445e6086c826e5880563102985e6d34bcda6d79b4eb036a2606d48bcda7981b51af369c5d0206b62c9160013ac0028)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7474 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (25, 0x110ee520123c402be08968a9016c9202925054ccc7c48cc0689c7f0474303d705c62d3ed55d7a09c4265224416b7079b3f780990ec08f9d024db9ef90710918de00d1b001d354dc6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7475 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (75, 0x18f3603570a24edd6473da03254ed64b4645d59a9d2b9fba1383b4271d684de89194378f37031e6c86764e5cdaa1d9b4f9329df7c2a743c934f18f371b1e6cae050aa9ee0998b330b1665e61e4f0c0c8dd7c5ae2f8a195eeffda8997d756b14607c3d84b0eb9b91b2ef57ee6e455b8412b408cb656b4c616d50b9b3a9ed98760664ec13e6d44cc8af32e15e643eb4286d303c2ab71d15133b6981e2523db5a39c674738be839e74f6fd39dccef379062637664bbdb394ca430d34be4b1d84764458cc811238eee3b22046691d8a96251390121a69742cab3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7476 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 4 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x6b83cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7477 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (7, 0x1bc5aa764d976f0ad8dd0073b400af64627ac0024)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7478 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (41, 0x7ec02c73d9e5f5176f4ae7f684e12918dfdec65bb369f1fc9237f632e9eb00af16663f9998ef333357c5bcfc32565b8411eea7c02e6ce7b09277518e0ad09ff48f4c68e71b74720b9edfa51d910b9e2fa7246be89c802402c8080b860b8c590f367dc000bc805883430e6667461c4020579b4cf00026)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7479 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0186
