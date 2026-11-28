module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1665

private def images : List Nat := [
  0x33840832c99d144010c262a4fbd60812080542cdacdc651040932898d9c61200482a477de8c008c463acb9d608300447220dade4a1180e41151a4ecc100c4732898de4a010465220dacece01048619cb9d6d00088642a4fbc68c008c443acb9c68c1008833291bbe4a00000611477a04001046532898cece010c25220dacece4080482a477de8c34902056e4545ed3288014ec86be913410204ec453eadb808ca20535b8d0159c602ea46466905e0612ea893da51518604ee453e2978912b900bac0ccb8912790155c0cc31002439968cd553100243994bc5536cef032ea02392312914780919d98612a97780914cd8614112680cbad9c4322576804f8d14414257680cb4d5c46d5f232ee024123ac6ce32e602312304d8453ab138d3765144046e2449e7038c245eb06957311006749568a594a0912b900d5c0ceb8910a900b9b8cca008cb20535b8d0b8910a90135b8cc3204025e0aa3e4d020467524b2b6161180465a134add5b55c402666835631180464a154add76de4813ea022a2790910b900bab8cc90910b90155b8cc5008ca20579b8d05008cb2053ab8d085e48136a0229e79de08136a0229e7008ccb2893ab910008cca28979b91071a15b900d9204a5008eb20556c0d2041d6a88cb2b64850912b900dac0ce652d1480877c942732d3480878d14200910a900b9b8cc100d0bd1534b88cbd5c402666835630008ca20535b8d0acda813ee022a2750910b90159b8cc9d144046e2435e7008ceb28956c11200910a90135b8cc32880156c86be338aa97780876c9028808cb20555b8d278912b90155c0cc0410234aae595b731002439948cd56038c245ab0695733100243992bc55411006751534c5963080455a147b51211804749155b6161180464a154add6a0912790175c0cc12912b808f8d18612a56a808f4c58613910a80cb9d98432216a804d7c94413a16a80cb4cd845091279017ac0cc100d27d9554c08c8204034aae595b7008ce9a8976c11400912790155c0cc11006721569c5940288c998577d1105008c8a057ab8d21100664114bbd52008cc8a897ab912baa55780876c10205dc6146a869573a8910b10135b8cc]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66600 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 2, 1, 0, 0, 0, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66601 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 2, 1, 0, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66602 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (3, 0x81d2c08fa68012df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66603 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (49, 0xc1afb0ba24e306bd8b25a785d17c2438b816dd5460d9f0c1b391836623b252c60d8315264a0ba25453a2702e8ba13b0430b6e1e306bc860d73921c5e2438ba16dd042db8d0c1dbc183b5e30769060e540c1d9e18390a465a1c60ecc9092551e24d03b253068b788c1d6c16c2082bd6284c5bb8801420e9c941cc37c325e585b6d30b6d2e0e1938203ac838641)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66604 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66605 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66606 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (9, 0x1a932e1835e2486cac90ecb921c5f3368c4604d64bd0c6121bf0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66607 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66608 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (13, 0x1d0b0d3d60426c6b54e85859d0b0e396e4672dc7cd8d6b9b1ad63a161872dc70d8d6a1b1ad3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66609 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66610 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 1, 0, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (37, 0x22170c442de6b738d951e98a216c9442924885ae110a192dce335b9c5ea8f6d566d592cdabe57b5caa8f58504464a94642528c74a150d942a1fa8543b4e020a994ccd2b44e208919490474885a1910b552214104641fc86ab6d0d56422168f434c9a869929044589f00d3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66611 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 0, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66612 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66613 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (68, 0x659620ca9fa9964f9ba9637659688cb2fe99547c32aa6f6c4224884c29b1d5bb63aba6827eace9d05109aea2134c5b9c68d4530d953a432cace654ef0549951964c9a8543e7358da54996596591b8689e6597aedec1c595518a2133f6c42cc884c8d0d32c21a657434cb286996d0d32b21a65a654fc6ca9f45a8b35351669655156caa1a59553432aa5e44260c884bf5a09fbb413f6674e748699b5965e7b2aa2962238ac44719965e3b01191655446caa849888e5b01194080eba101d797c2e0ae85b5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66614 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66615 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66616 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (34, 0x1f0a47bda72f7825d4ca9f91a8b36be14906a2f4f0e78d5f9ec7b2a8bf6554d4884c15a099a3416a46827f30a96aa08a311814683028d8caa891889b2c01ef46226e4d45e99f9e8234167f7c2928f8524ded396bda72c7825d8f04badd8b33b413a6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66617 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66618 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (47, 0x1744a060d7c164b500ba2fa4871a02dbab0c1b3f183674306cd02e8908c1b0a2a4c9a1744ae5e99985d1756f60a016dc4060d7a0c1aeb2438d44871a42dba105b71b183b7a3076c060ed28c1cab183b3e30722654eb50c1d9a93340120f0463eccac63d3e183add1784162f082098b781002871316383987044c58d0b6da816da60203ad038642)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66619 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66620 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66621 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (9, 0x4e1ada1835e6486cb090ecc121c6b9b68ea605b16650ef921bff)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66622 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66623 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (12, 0x9e395272dcb4d8d70cf1ca6396e566c6b8278e564f1caa396e5e72dcc4d8d714298a1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66624 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66625 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66626 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (27, 0x13c7290f5b38d618499e394b3c728ce5b929cb7213635be6c6b7a78e511cb71e3635bb3c7280e5b911b1adc7c293f5699eea08c9be149d7c293d4e9c5ded38d0012e80025d34a3d96887a350885a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66627 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66628 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 6 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x1b1adb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66629 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 2, 1, 0, 0, 0, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66630 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 2, 1, 0, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66631 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 1, 0, 0, 0, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66632 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 4, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66633 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66634 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66635 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (3, 0x16618d2c031ad78bc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66636 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 1 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x5a7888)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66637 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (8, 0xc524a18637eb0031adf1251bd31bf764946e09285b18df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66638 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x638635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66639 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (6, 0x3406fd671250cc31bf97d74724c6fd99250)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1665
