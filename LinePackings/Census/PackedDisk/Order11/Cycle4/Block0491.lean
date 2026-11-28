module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0491

private def images : List Nat := [
  0x90034950711809418b3386920000608ca23a089008e1198a849148190e90815611440315230ab043806711881524a8100a730469d608201ca6185492202454807c8cc54404a204f51a1268913202b03314f0128814946741b514006921cc2281015664434ef5005001a487308a78a440510662a20250c28a90e64cd0a80537214460052201e83315104052a910d3bd40248c2a290e645d01526032d2c20050202483314f0122813146951f450271230e34b80a04e2461c697009130a8a43993a3c13891471a58013c80920cc54450acc082198a78880351928a5ea30804a22517b573752203088a434c201248851ed58046835122be8a9c2ad11808511c2019cc22a71a200e9c4061114868804530ce9a6b0008049220f3b56620052551af8a4c400a4aa41af48880351528a5ed84ead11808511c81009584de76ac488d40a219cc9808aa09e83424d2004864e8a3be3095566101cc2200455052419d06808ca09483424f12255028867322ea4d66009b04126e202b14b5633d1c404e296ac67019d12094ca490012a4433131a380674c8253234438c0246b348d6d01154138c86c26810092ac1e76ae8c202714b9633808aa0986441d39b080ac52e58ce01224433151a3848950103118e5b8c024e1548d6d40804a424f3b56810092855e76acca1026da262f2994204db54c5e5049448d5e919db4011426191074cc400953651f14988012a34935e9140c0a366e4aca0a289193d233b58201106742b3598801299493e2932040a364a8bca6408126d5517944e3028b9b229281c61566b834a9051847ce271a5639a570a38c0230749a5d161804508803394caa6711100662a934c5e08185574da55a40811a1492cad7810234255595af40954048c4741a7a45ea9b040224754ae1371804640d26a0027d1443ce2f5558201134449a61020e2280c22a3499c6971802412ac53e3383aa9600879a840119c8941656d18e202b34c1633c8d0a81022314f90954020c4741a600904731519d5cc202899aa271b804608c85525030804522548bda61008884a8f6ac061220eab4ab9d1d3598026c1049808a130c883aa39d5704b8c0232001208662a93708c023ab09a56d6008a138c8942a610088ac24f6ae42450103118e5c0067104a652481cd31655c4019623008e942a95b446011d0acd2b6d4d06a0027c9441cd6975604019af451a6102502280a232748a4677cdd5598026c104,
  0x402848a325033880608d453a0890006440026bd440104c519d34d600028482020e33004328507226caa84c44880ac0ce0188253a146a24812a12202ae3308053248151c680086509cc44693301c24309092a82020ce51291648806094e352488429262cce1a480010cc709538d104030ce50a90448045091464a067180483942ab512100ca438928b28023046a29d0448403220c255ea90048229c694594]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19640 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 5, 6, 3, 1, 0, 2, 1, 0, 0, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19641 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 5, 6, 3, 1, 0, 2, 1, 0, 0, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x2595ee04d10fca0ee9e4e5e62272f3284d024c98b7644c5bb325968f924ab2492559447807c0b20f905931d48900d44480691f40808b4dcc48900c64480621f408105931bc86a33243519a20bc908fa03c078e5023b42121da10a0ed084c4233323673be15c47e05906102c8310164c220b260f8e498e85a6e862d337a0b19188ca22dc61009e1642c70b26680b510fc7257181632291b3da00650e606a72482d33950b19cb0ca22d86111bc13443e09a04a0ae03405f0d922b889f16a2300ae03345711362686c814422409a1ba44881840d47f81121e78890f444233301e2d450ea86886cc4382c99a6164cc90cb14a0590b68046442142bb509a049038d9100d0b640e3645082dde838d91c1ad11c0b62e405b172825c1a40462fe0685b10118c3811f3740463100119f5),
      (14, 0x2c9902436c58082de095c5bd0ae2dea5716f62ab5df955af00aad782164194298c7205930942c85da164cda)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19642 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 6, 3, 1, 0, 2, 1, 0, 0, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19643 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 6, 3, 1, 0, 2, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19644 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 3, 1, 0, 2, 1, 0, 0, 2, 1] 5 22 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (32, 0x392b601c15aace0ad441648813714b51b8a5acdc52d86c20850b26709b0a61cd681a85e4bde34945a04d0240ced5a0105bbe3214ac190a564c44aa45e4a78309f31184fa1cbc96e25c4b362e25990046764b035fe5b1b072d8d7496c6b8cb036160119d8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19645 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 3, 1, 0, 2, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19646 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 6, 3, 1, 0, 2, 1, 0, 0, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (46, 0x10052709269583e93a320088bd24d2b48d545a4934ada41a40d20d20880291f472bf3a09608504b04480221c3f30162355128fcc05a825e3e412f1fa00823d00440c7b24993f301a2296d4912b15e8958b044ac58a1921f50c912e8029d24014dea19287d0855dc82581d412c0fa09608100584c802c033f30171f4ab18f67d14795c833cae421d8b4ace855a4742ad3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19647 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 6, 3, 1, 0, 2, 1, 0, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19648 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 3, 1, 0, 2, 1, 0, 0, 2, 1] 6 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (33, 0xa74af953a576a9d2b7d484e20991a054c9c612899ca932b0c2a113de4c8c88a64dbc92c31c69636ce508a0aa5862153e4ac8964315412c0f270721d3621b6991cf84ca1b7a6589d932399099435a412f20a0979092c38b49642523cadf99e56fc8e858cc9519a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19649 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 1, 0, 2, 1, 0, 0, 2, 1] 7 30 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (28, 0x610710b0838895640aaab27f42c0d852dd2b39804a94b74ad11da10d2f8f105786f32bc37955e1be6af0df30046246ba27555ba5762e529b96e95d6b74ade5ba56ead07285640708b11649570139ab48311563f1aa80ab6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19650 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 2, 1, 0, 0, 2, 1] 7 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19651 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 1, 0, 0, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19652 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19653 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 0, 1, 2, 1, 0, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19654 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 1, 2, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19655 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 0, 0, 1, 2, 1, 0, 0, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19656 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 0, 0, 1, 2, 1, 0, 0, 2, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19657 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 2, 1, 0, 0, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19658 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 2, 1, 0, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19659 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 1, 0, 0, 1, 2, 1, 0, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19660 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 1, 2, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19661 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 1, 2, 1, 0, 0, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19662 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 2, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19663 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 1, 2, 1, 0, 0, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19664 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 2, 1, 0, 0, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19665 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 1, 0, 0, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19666 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 2, 1, 0, 0, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19667 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 1, 2, 1, 0, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19668 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 1, 2, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19669 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 2, 1, 0, 0, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19670 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 2, 1, 0, 0, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19671 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 1, 0, 0, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19672 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19673 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19674 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0x33d20159a981acd4c0e6582693202fa58e60e2c400f9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19675 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19676 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19677 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] 3 5 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0x760ad63ac5535d62b4ae80f5e74076fb9c3dc1c835bae41aea7000b3b8c3839c002ccde166f6f0b38b702f79b696d6d800e96b88063502da5a45beed000c2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19678 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 0, 0, 0, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (36, 0x91bc4748212263ce33d1c2f8f8d9767c6cbb7e32c4a917592b8a142dc496c0e0a24a4f916798847514423a861cc7210d5a7785196a425c3de0f0907052cf6819767c04a159fc0e76fc08837d805ebb92e45ece33ef94d5c771fb6bb8be09e850b6f6719e7a14373c963e5e2be38ee5f9e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19679 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 0, 0, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] 5 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0x4b0564a5865c70512719596884a6461e4ec67b24914d)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0491
