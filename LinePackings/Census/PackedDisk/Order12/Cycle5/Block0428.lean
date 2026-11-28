module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0428

private def images : List Nat := [
  0x2004895d878aa8e20048a5d878aa6ebc102012b253cedbc902012b153cedbd144009f0449a7a5e48101ec22a2720048a45879aace01191bd44b71a4820048b45879aaae01194bcc4b71a08a2880122f26bcf1a2880122ed93cf1011969d44b71a08b3e2a202861224d9204022af1a3ced01193adc4b71a08bc902011ec55227a3eca202461220d1224fbd40b8198412217acc0b71984b2040341b3595f58890dbd013511c635dea10290231333514400af2435f135e4a1028e231314308012ad47c4f388952bd009611c615db0302aa23a69156ee3026a232299894fbd0096120698804659478be880267661222551e704676511e2451a735da81028e22a718808aa5c4f6a2463514400af0449af35e481028c22a2f3494400aee442ad9890fad80b81984b890dac811511c67594201275624f1355a81024e22a377514201276624f13494400ab0435f7b808a9544f6a20635a081024c229f599a0dad8097114214eae302ca23131155b0302ca23933b8910ac80f51186a808a9584d821c6a8910b480f51186899d59d809611423494400ace441b5356081024c229f70557030ae4449ed1556e302c8232330566e30ae4441ab15e6c30288229f114eac302c8229f104d6e30aa4442ed04e2c30aa443aeb14d6e302c82329115e2c3028822a4f1466c302c822a8f146cc3028822a4f8804aa4c874b2ce1566e202e8341ab34eac202c8129f17804895c878aa8c8804ab4c874b2ae65a06012747246b7808aa5c4d9220665606012767246b64902012f4544ef78912bd0115118665102012f3544ef78048a5c878aa6c]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17120 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17121 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (17, 0xbe3ed14dfa21462c028c5109e9271130941f8fc8373c58518be09cf2a02621c090ee03218d05324c0a647c09728809b84)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17122 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 5, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x4877507d4b88fa971a2bba746c8e2774ddd15dd321245f4248c0849178d88fb1b11f74023ea7d4de8f62ce9711f9013102026200b88fc1c91f83923f26a47d408c4019459d3123ee046204ee9bd1891f606308265153cc48f50318423ba6ea6247a4e48e01c91c13523786247c4e49109b120f3624206a483408dbb99459b312420046de004dbb98920f2e2442583b40ac83e95907c2b1fc2563f80a053c1387a825165a4a2cb0b07691590822b2102563f98ac7f2940a83270f5a4a2cc894598960ed12b211e564238ac7f9958ff22815084e1f28945a3128b45221b0a3e38207c7030f8dbe1f1b7840189c742d70d863d1b0c764436087c7068f8e0b1f1b8a3e370c803148f8dd91d0bae36197c6c32e8c8608),
      (96, 0x13700acfd75878ac0be4725d9f86bb25e96c6978518b10a3146bdbd2844c242b3f6809cf281f91e9767e4aec9815b1a841462fc273c9809886053188048728090e5832181064304b6350414ca0051933025c64026e0961e232c3c5158789cb0f10161e1eab350c522596a44b59489698298bb554938aa9275552432aa4870530d0aa925948aa6291563522abaa4562555dd9aabbbb522544a247d1449160f8dc91f1bb43218487c6ee0c86184548bc8a91811522fa2a4574548ac8a9161008de1711c12e238084ee9909dd39f53773ba5c62f91c4ee9711f52d43ea5aa9dd754ee96a2124564248ae6c47c4d88f49b11ea3ea6ea7b153c44c210898414d77509aeea535dd51f537c3ea6fa90eea52b23b9dd37c),
      (96, 0x61e1e6c3c3d1cfb64b770f3566a0eacd41428c590518a60a314abdbd2dab17a88984711308cacfdb159fb5b8bf6a4ac8f0c3c569b5fb5a564790fc8f0dafdb11b239b0f0f56d7ebe8d91d1bb8acb6bf60566a20acd43d59a870518c30a3184a463052b23e35632352319002621004c418098820231040a632014c6081188367c646aa630808c4207e47c5531860c61199f17aaa98a506308ed3bd2d54c530318450530e60a61bd54c590299480a32721464dc14c9b011b7c67c650aa64dc08dbf009b7c553272a4652159faf32dc0065b688cb6fb196d8eab35040a3148c72ff044c222b3f6965b804cb6d1996df732db1f566a1a1463018e5ff00988505318ccb701d96da5b2dbf365b6460a61c828c9ab1cc03),
      (15, 0xdad439b5a87b6b5106d6a0adad41db5a8329186f5230e622611559fb02b3f5f61e2b2ddc3d45f23a0be473)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17123 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17124 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] 8 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17125 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 7, 6, 4, 1, 0, 1, 0] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17126 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 7, 6, 4, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17127 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 0, 7, 7, 7, 6, 4, 1, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (39, 0x11add0635b8d47b4628d6e851adc6e2da3ac4a73a874cdb0a96aa0d53441aa5e8354d506a99e0d52ec1aa5a8354d2fc56960d3f1c1a7d1834fc9069f8a0d3e841a7cf813bbcfc54bdf554e3eaa9b793010f462b1e4c12bb1af27635ceec6bc5d8d7a3b1aeb7635e6e84c19d097eba1305)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17128 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 0, 7, 7, 7, 6, 4, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17129 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 7, 7, 6, 4, 1, 0, 1, 0] 7 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (17, 0x46b6d38d6d2f36863235b6a46b6989943bf28472e588ca4a136583544706a84a0d5124998b89331392662ae40c8f3f15e0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17130 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 7, 6, 4, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17131 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 6, 4, 1, 0, 1, 0] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17132 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 4, 1, 0, 1, 0] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17133 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 1, 0] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17134 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0] 7 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17135 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17136 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17137 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17138 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17139 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17140 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17141 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17142 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17143 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17144 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17145 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17146 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17147 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17148 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17149 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17150 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17151 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17152 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17153 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17154 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17155 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17156 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17157 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17158 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17159 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0428
