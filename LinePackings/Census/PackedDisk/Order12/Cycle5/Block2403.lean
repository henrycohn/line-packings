module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2403

private def images : List Nat := [
  0x40804bc24c551e732040bc24c22a8f02046bca0c75565628808da861224f0288c8da667552369a1540813b388a8808a71856a490d01848b3a12695753004873094b45533004a83894b4d8975a69011833c68a33ad31008b4c594610069d9c88556341a17508159b88c7c9428de860118901a1550913695f712a573008f8a594052ef122476957030048b3092a3d516d6065cec2011c9a99d340811b308a95a27551834b8803004873092a59519d9c65c68201189110069214e65a91100cc72096a4950008cc51111b4dd5710029d98855227118049220c75aabbd24a3c5881008e0094c9190ea5e2530048b30909514f6008a71856a4910859c65ce820118901848aba0a95da5019d340811a308a1da8c4cdca200d0899d52004bbb512331d5100899c556332d3100898bd548b0804cec233aab619d52004bbc112a8910718179288c8a8807de861224d6c9027de8601151819d640813a308a8a8807da861224d819d6408159b08a122153008dbbd52638804cec2342aba30804c6c233a6b849026de860114fb41026d6460114f041026d6460114fa99d6408138b08a999d640811a308a9008a408cfa45969008a408cfb4595a46cc1a6603396550910200cdacdd6052d32322b48cef999d72004b6c1146891281817a288e899d62004bab51230048730979515141a1550813b388c100ce42897acd91122573008d7c554122163008dabd520008a408cfa459311006821566524f100cc72097a4950100cc82096a494f30048a30968494f100ce92890b518911804821d465a6b11804ab99255a2911804b39925522900910718159288c02040ac24c229e78cecc1a6a033965bc68c1a660339658de4a3bea0121a55008c408d1b4dd53004873097a45534095281817a308eb3271011433be88100cea28969a5919d18a3c6e0121e5940c06deaa23923331d6100899c554838c0ada6a23123819d540813b308a33297100898bd526a040bca8e22a279d58e1a6e03416571002ab15245a2771a172004b6c914619d62004bac112aa040bc24c229e78008a408cfa5993b008a718549410d052ef22a2d38d3304af5122076956e65a71011433be8864ece1a6a034165732b3011433c6c89b2d1011433be88ab271011433bec8b19d52004b6c112610029d950451e76524a3c6e0121e57518a3cee012225920406d2ce22a27819d7408159b08ab99d5408138b08a8090e200cb9d99430048a309693d513004ab3892a458982040ada4c229e76008a71857a49108091271817a288c30804921566468f42840bca8e2322771a162004bab51282040bca8c229e7a19d62004b9b51090910200cdaadd6,
  0x12216510159b8cc1221651013a38cc12217510159b8cc0115282057a30ce1221551013b38cc8de8c1a6603396533a372004bab512121d6200cb9c594820409daac229e712216200cd9add401194408d19add601154408cf8cd9601152408cfbc59412215718179288c33a772004b6c1140115271857ab51033a352004bbb51201196408d19add5121d5200cb9c59612215200cd9add633ad52004b6c11212216718159288c928807d6c61220d01156408cf8cd9501154408cfbc593]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96120 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 4, 6, 5, 2, 0, 0, 6, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96121 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 4, 6, 5, 2, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96122 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 6, 5, 2, 0, 0, 6, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96123 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 6, 5, 2, 0, 0, 6, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96124 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 6, 5, 2, 0, 0, 6, 6, 4, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96125 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 6, 5, 2, 0, 0, 6, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96126 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 5, 2, 0, 0, 6, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96127 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 0, 0, 6, 6, 5, 2, 0, 0, 6, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x24c7c01d941806a00724c7ca06a54824c7cc24c7cb06a54a24c7cd03a247232511231fdc1d948a221900213adf1d9425171a1a20407211a6911fc3881eaf8b0d296511a84e0e3e2c0d296211a8500e3e3111a8510e3e3b11a84f0e3e380d26331d947b08136e0217211d941308138902173508138802173402173306a29106a28706a28d06a28a1c13be1b86091b86071b860a1a1ef419953b1813720a98e21726a51199de07151306a589163b2615438d06a2ba0e405314290a132ac5132ac412a08806a0170a98e40fe0bb1199df07151006a55b10d1f90fe0bc06a26d0e40620d23f60d23c50d23c20c1f5f0c1f480b05f40a98e309e2ea0818ed07151206a5580564cb0462e6021b640219c703a24503a2440219c6019ecd019ecc000ddf),
      (57, 0x2b9b900715472dc85a0d29260720a30a936f07153d2f17502e13db0a937107153a2dc6542b9b910715442dcf8c0d23a80d26250d20651d94842ca06b2c8d920b05c22b9b8f0715492ae7ef1d94192ca0742c8d9d0a937007153c2ae6e12b9b920715462ae7f023223c2324e3231fcb26d63806a57726d6370d296806a00517295b06a574203e4e29290728480f06a54d27d46f26d63b06a55026d63a0d23bf0d2636069ff3251c3706a579)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96128 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 6, 6, 5, 2, 0, 0, 6, 6, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (49, 0x715b2231fc13f956d07156a2dcf720d261a3f956e07156c3e68442324d13d4f5206a53e26d6390d263024c7c406a53b24c7c523250d3c8c023b86883a80493907533907583805903805923706a13706a23692173545e81199e007159707151f06a54434c5d30fe0ee0e40653692183545e70818f907159907152106a54134c5d50464b80219e033893a3288c231817a3000eb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96129 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 6, 6, 5, 2, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (46, 0x720234686502c8dfe2c8da807201c409f2c072000451402071ff9071ffd1d9fca440d880b05ef409f34071fff2c8e102c8dcd07200807200a2c8dfb41c1ca42a0ef41c1ba41c1c41d9fc9409f3203c1b141c1b603c1ae1b85ff430e391c13c207201042a0f007200f41c1bf0b05f0409f35409f332c8dde000db12c8dae07202507200e409f2d409f2f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96130 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 6, 6, 5, 2, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96131 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 6, 5, 2, 0, 0, 6, 6, 4, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0xdb24785e407202d409f2e000daf0715d40715d5491f0b481ec54785eb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96132 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 6, 6, 5, 2, 0, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x6a551533bcd533bd006a552533bcf5221f65224ba521fbb5694c15819ee5749995694b0575065575061574fd9574fd4502e835028705746ca5746c650286e4d461a4d46184d45bf4d45be5745fb5745fa5026045694bd5495435196455694a05492925192a95492935192ab5192aa06a2ac06a2a606a2aa06a2a851960a559efa19954853193d4e54174d463b06a58c4e541606a2be4d4636502eb7502eb406a01a4e53ad4d45d406a55e4e53ac06a26f4d45d25022ff5022fd491f04533bd554928d06a55c533bd45192a45192a85221f75192a7481ebd3d4f5006a53f4e535d5026014c127e4c127c4c127d4c127f3c8c064f86923706a73706a83546554d45d506a5454e53af4d45d34c12834b12184c12814c12824b121731817b4a00ce),
      (38, 0x41c1cc42a0f841c1bc41c1c6569fe25a9f57533bda41c1b74c12875b0e9b51960b42a0fa41c1c15a9f594e526a06a5814e526950287206a00c2847bd06a57f4e53fc502e8528481006a5544e53984e536506a5564e53645022fa502606069ff5591e4f06a58253257a5694a406a00d533bce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96133 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 3, 0, 6, 6, 5, 2, 0, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x6a29006a28606a28c06a28906a28e559ef71995456e1b936d99a209e2df64e4b65f163c06a5882ae6b82ae6b206a2b92ae6a40d2fb90d2fb20d2fb112a09606a0166d99a509e2e064e4b75f163906a55a2ae6be2ae6b506a26c2ae6a70d23f70d23c60d23c30c1f600c1f496d99a46cd3536cd3515f163a06a5576cd1f86cd35406a26a6cd35223226623226023225f6b1ed76b1ed66997e75f164f6ae73e0d261b6997e85f165068c52d2324d23d4f5106a53d2ae8480d263168c59806a53a68c59723250e3c8c074f8693670c4c670c4d6605996585963706ae3706af6092823545ea64e4b85f16525f163f06a54363d3af62673a6160ee6092835ec5e95ec5e75f16535f164006a5405ec6555ec5ea5ec5e85d0f2a5d0f293181795c0177),
      (93, 0x779e015f164a6ae7520d292706a0aa6d97225f16442ae6dd78232e6d97255f16422ae6e2779e035f16476ae73f0d23a90d26260d2066779dff5f164b7166915694a62ca0726d97245f16436cd290779e045f16486cd29523223d2324e4231fcc76e54406a5762ae7ea0d296906a0042847bf06a5732ae6d50d2fb028481306a54c2ae6d976e54506a54f2ae7ed0d23c00d2637069ff2591e5006a5787166d65694a506a00628481206a5476cd36b6cd36d06a5496cd36e23225e232512231fdd5694c25819ef7267dd5694b17564be72677b74640a7267cd0d2faf0d29666fc85b7267540d29637368642ae69073686370d2946fcf8d7267400d26345694be5817517166de5694a16cd36a70d28f6fc6536cd36c232510)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96134 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 6, 6, 5, 2, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (32, 0x5f20595a9f515f204d5f20475f20465f204a569fe45a9f5b5f204b5f204f5f205041c1c942a0f941c1b941c1c3569fe35a9f587a41b441c1b57a41b35b0e8d791f815f205642a0fb5f205441c1be5a9f5d5a9f5a5f205b5f20525a9f535a9f50)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96135 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 6, 6, 5, 2, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96136 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 6, 5, 2, 0, 0, 6, 6, 4, 1] 4 9 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (40, 0x5f205d5a9f525f165a5f165b7d958e7d95875f20385f20365a9f5c5f20344c14fb6d9b455f15f52ae6bb502f2649208c6d9b4b5f15f22ae6bf50235a491f386d9b4a5f15f37ca5f952221e481ece6094e55f15ff6267434c14e64c14e44c14e550231e4c14e750231f4c191a491f0a7b1d23481ec44c1919)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96137 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 6, 5, 2, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96138 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 5, 2, 0, 0, 6, 6, 4, 1] 5 22 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x4785e9491f0c7e16364785ea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96139 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 5, 2, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96140 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 6, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (56, 0x8a97a38e8db9891f85891f8b8e8e04860626889f61850d848d86388c85a38a97a5878dbf891f92891f9a878e09860628889f63850d8681863e8085af849489878dc68b9e8c8b9ea1878e0e86062a8b9e9e850d838186608085d88a97a4878dbe891f8f891f97878e08860627889f62850d8581863d8085ae849488878dc5839e86839e9d878e0d8606298291e8850d82849487839e6d839e7b8291f081865f8085d77f166c4b1216)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96141 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 7, 6, 5, 2, 0, 0, 6, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96142 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 6, 5, 2, 0, 0, 6, 6, 4, 1] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0x8a97728e8dba9313f0891f898e8e059106369105ec929f398f0d7e8c862d8d86398c85a48a9773878dc0891f90891f98878e0a9105ed929f3a8f0d7f81863f8085b084940c878dc78b9e8b8b9ea0878e0f9105ee9011928f0d7d8c86318186628085da)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96143 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 6, 5, 2, 0, 0, 6, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96144 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 5, 2, 0, 0, 6, 6, 4, 1] 7 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x96073694071995875195874e95872195871e95869894069098073097070e95872695872495869b97067f9587449406c594073d96073594071895875295874f95872295871f95869994068f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96145 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 0, 6, 6, 4, 1] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96146 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 6, 6, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96147 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 6, 6, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96148 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96149 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96150 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96151 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96152 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96153 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96154 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96155 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96156 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96157 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96158 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96159 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2403
