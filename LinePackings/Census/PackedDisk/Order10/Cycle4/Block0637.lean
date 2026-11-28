module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0637

private def images : List Nat := [
  0x80818489314f12184019d35c64e1a62c3008a12144019d36440482046649cb011c8119526462f0119338d2b1224c2020e32e2f0115338d2c1224a2020e330049bd02530d0012704094c338027a8883424d69a481020e22a4261006441cb99a08101cc229a29c0c04288e7c40454ce34b18651002741121c5c99b0ea2020e1a66c3008a14080339ab4cc4a6180493d3133040229317c84a3008c7c533801f2510cc48ccd009522be2934c40229317b666510027410d801337104a61c523008c7c52b69a4a1020e2264f0115138d2c330402292f940cc408048bd5212080339ab9c44e200cc5a63214480331697c8d11008a4be4d33402440af928cc1008a4c64f91944009d043450200ce6ae69148c0231e98ae069284073089120c0229af9444a3008c7c66981a48101cc22a6e1a62c3008a6194400a1243c123090d8bcab0448a93d233b4cd009122be2a801b23088a43e606c0c22290f03c04544e34b04e200cc5a67180a6e3010a232628b8c04288c048c24414f6940f0119138d2b121860121253c4a71804449910126c3095043a4f0119138d2b1394401a13624d2200485b5f1331020127153c4a718048498933102011d3544d0200485b64f7c40464ce34ad91011d338d2b50a6c20110338049b8c25410d14c80339ab4c5510119338d2e78a6c2011032c53200cc5a62f0444664d255b811119d34956d60a6e2011032e428b080438cb148c0229af8a4028b080438cb]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25480 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 4, 5, 5, 4, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25481 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 0, 4, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25482 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 0, 4, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25483 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 4, 5, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25484 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 0, 4, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (19, 0x501290649b44908e0e214c1926e0e2154450ab0e21503023c0b02b424129041fe0107fc041fec19286041fe4107fa0305c003188)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25485 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 0, 4, 5, 5, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (19, 0x88c01222a88a47fb291ff0a47f8291fe8a47f9194a189817025328c88d311d2a8884e931e328c74d311b21546c8541949b8590ab)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25486 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 4, 5, 5, 4, 1] 4 3 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (5, 0xbc23c1949b4b508e2a02b46c853)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25487 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 3, 0, 0, 4, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25488 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 3, 0, 0, 4, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25489 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 0, 0, 4, 5, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25490 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 3, 0, 0, 4, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (30, 0x3e541045159414fa0f14583c51711142a3c51510817a414de4f14533c5148f95053c515cf145b3c513c4513f11449cef10031c4a8e038d0b02cc24131353878d4e21353880dcf18353868d4e1b321160c7190)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25491 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 3, 0, 0, 4, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (96, 0x4205e1c8c0f414df11d10d4752d1c4ae925328445d4b11752845d4c117515a98a14731c51d1076fa62da989f474431b5bf96a62791cc73474424889102234b845141114500451431144e4451291144a11cc6d474411a41b26906cc4458211161cbc028491165244586905bda41706905b8ef1033bc408ef10131c4a4c712831c49d9899064269989a0f4732411cc99600865780880c08f4e038e0b02d82c0b50b02d0241300904bc2412e5c26c56d2e4582e6d28d2c4a33e95c9f7222fec74aa3546a3445d215470b845d1c11747d4177847324d28d2a53684d4177947327528d2b4f065c0c1b34d161d1cca14a34b8bc0b6222a6924d4049350524d42473254c718f31c638c718d),
      (36, 0x7a2ee5908941175591cc6f4731d11cc726421bc4514e4731b1a41b4111655f9d617e456dd860b7d17e1d98c91175804907e114569e903e4744151d10a79416dc9094414fadd98cc6a6275d98cb6a6271b50234450f1d583a7560e11d4b24205f10817d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25492 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 3, 0, 0, 4, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25493 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 3, 0, 0, 4, 5, 5, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (65, 0x214a1e85287c8890f1144e214a1c6906c5a41a81116044457e6906704457549112924449491121a416d6905b1a4169290f40a43cf49117a14aa5222fe045d1b852a4614aa0852a8c88a964934d214a97292070a481b49354e255a4114509a41a711161524447373eb524d33853b0e14ec0853b0a14ec1853afcd4e9c353a60d4e99323500444811112104447f1111de08472870ce21c334870cd46c3fa81156878c9711377044dda852a6e08dd21b217204f02)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25494 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 3, 0, 0, 4, 5, 5, 4, 1] 5 3 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (15, 0xbc0592f082e04558813c0244385910e1a395e74205da395e88c3ad0c71260904b528e8a8a3a00c718c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25495 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 0, 4, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25496 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 0, 4, 5, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (37, 0x2983b76905c5a4159290f34a43cba5107e880b8292064a4817a113ea7c0799f029e580469600ea6424a990926743f19a0e825804096012e581959a2086683d596055a58186990922542d993072264066950b9a4c1dc96018a58211960152581f2950bfe4c227)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25497 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 4, 5, 5, 4, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25498 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 5, 5, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25499 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 4, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25500 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 4, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25501 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 4, 5, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25502 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 1, 0, 4, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25503 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 4, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25504 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 4, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25505 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 5, 5, 4, 1] 4 9 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (1, 0x2a030b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25506 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 0, 2, 0, 4, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25507 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 2, 0, 4, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25508 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 0, 4, 5, 5, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25509 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 2, 0, 4, 5, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25510 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 4, 5, 5, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25511 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 4, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25512 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 4, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25513 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 4, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25514 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 4, 5, 5, 4, 1] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25515 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 4, 5, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25516 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 2, 0, 4, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25517 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 4, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25518 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 4, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25519 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 2, 0, 4, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0637
