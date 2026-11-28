module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1305

private def images : List Nat := [
  0x5444820194919d6a3c0440a4a61a174b080bd22612a4f4b880b326612a91ab8d020192409564b0809da2612a8f4b880ab26612ad17a880bd222332698a880b326233aa9246575500f6a046bb80481a4c50914010d050a556a1f75444820194919d7008ce512514b29712196302547120b85c0491a8c5090f10155232133ddc9892d3650095b8c275c0481a4c509145500440a4c71a1753c0440a5661a1453c48202568199493c48201568199453c0440a5461a16646970104b9b8c8a81c49d92a644e35404820256719945484820195819d6708c0bd26a23229808c0b3aaa232697d0482015781993646d30104bab8c88380491a965090d64dd50104bbc0c8754d02019240956a3c0440a5661a0b5440440a9671a4d20191a59433be48bbe4a8d0e023123010ce50a556a2177540481a565090d936d05d46023927838d22019440956b3993010d1a284854848202967199101046a2acd8224f758d020192409545500440a5671a0d75993010d1a2848232915580f9204601194128cfbc910732d3010d1a284883995010d3b284800912558878d18e33996102145111212a5701111a30ce1221501953b388c638d0202d24095400914611c79aad063ad3010d1a284812216201537199401848611d1a2ad365a91010cf928480119640a4b71a14008ce512898b2d201154309cd9221603291010cf9284803993010d1a2848100cea49056c2ca740d22019440956038d02019240954ac0ce9d960231237566c010d1b2848710169d52683563610149dd2253e2751012bd622435e79204abd1e023227451b2858455b8c0559f4448456c0c04918e8580bac8c211810955a4726eb809005124e33297991cc55811a20469bacc010d1a2848a9a00611c812ad37a1b4958455c0c08aa8c01053b38c88a9f6450456c8c0455b3858455b8c09808271aea441b5819c040a4c22a975522c01053b38c8a21b2858455b8c01180eb4e04626ab1180e85644626eb8808261aea43a9325233658095b8c28808261a8a43ad36890081aea23a758900abd1e2449a7008c853ed46963371a00612a812ad38100c7592255267a99c040a0c22a5702854b3e686962769a0040aae22a5769a0040a4e22a979900c7592255227a900a7326245a279900a65a22451e7]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52200 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 8, 6, 3, 0, 6, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (18, 0x5deb10bbd63152dc42a5b8c54d9509f3dc11ebfc1fc6403235185f12a08a43a0ba29c1a94002e83903893a02c9fc0e24e00b27c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52201 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 8, 6, 3, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52202 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 6, 3, 0, 6, 3, 0, 5, 2, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (24, 0x3de1f65f8edccfafc9dd7ba0c8d3871d66cdadc19a46af33ebf060d9a8bf221966fcf2a31b6509eb49a69012e4e525c9a8449a248519c0fb4f51c2478364cbc6c9970c1244)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52203 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 6, 3, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52204 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 6, 3, 0, 6, 3, 0, 5, 2, 0, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (14, 0x13739992e3b64dce50919d312a81d2467c247d0b88489251510ca1224e25c9da806730972209f64f8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52205 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 6, 3, 0, 5, 2, 0, 1] 10 254 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52206 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 3, 0, 5, 2, 0, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52207 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 5, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52208 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 1, 6, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52209 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52210 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52211 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52212 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 6, 3, 0, 5, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52213 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 6, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52214 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52215 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 6, 3, 0, 5, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52216 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 3, 0, 5, 2, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52217 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52218 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52219 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 7, 3, 0, 5, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (40, 0x789e8af13d19a65303b538d76a71ea6ea1146d433a472872aa82e2fa61b86fcb53be76994dac91cad88ccc324727587806a80dc1b86fc353bec6deb76d5dbb9a653134ca6e677342ce451992820311975619b28bd178d74c8aad1789584f42b0f01d62575ab0363540808a645f546d412783ac)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52220 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 7, 3, 0, 5, 2, 0, 1] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (6, 0x1d2302b953ea7a8c00e91819ca9f5bd4601)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52221 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 7, 3, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52222 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 0, 1, 0, 0, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52223 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 1, 0, 0, 7, 3, 0, 5, 2, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (8, 0x822497091be1f5dfdc1124c814f6f032bf1fe504bebbfa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52224 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 7, 3, 0, 5, 2, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52225 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (10, 0x2413afaf45d67aa761212b0e3a9a546c54689e189152a6627862c3da9d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52226 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (3, 0x127003254cddc9bffe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52227 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (15, 0x13b937a6792c4bcb8e8ea6a31d4d4a2a54fcee2ee8a954113c2325e5c7cf1a679dc9bb356a466792bcbca78)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52228 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52229 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 7, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (12, 0x9794fd2f29f2af1b454eecb9794f54c49225e53dd23beaa13ac5465a4e84ec5509d86)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52230 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52231 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 7, 3, 0, 5, 2, 0, 1] 7 95 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x569958)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52232 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 3, 0, 5, 2, 0, 1] 3 1 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (7, 0x15c65d6ccc8ad71998b031ad5c65d2b4c83569968)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52233 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 7, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52234 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 7, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52235 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 7, 3, 0, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52236 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 7, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (4, 0xb92d2b725a5ada5e15abc17)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52237 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 7, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (19, 0x13b92df17353de5aa59dc5cb796a9a678574bcb91c2809b850215ea37a2f45d77aa7632f2f1b03ac4c6c54bbfeff3796a72efc2243da9f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52238 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52239 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 7, 3, 0, 5, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (22, 0x36a0096c9a6dd78ecbab5a7f4e5c968cc43cfb880a36a8346534e7da59d194d59f696b30b76e53d3dcc2de194f4f31a612634bbdc6977f8d2f0322407634bc1)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1305
