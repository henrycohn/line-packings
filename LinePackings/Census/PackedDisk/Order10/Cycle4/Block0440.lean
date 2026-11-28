module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0440

private def images : List Nat := [
  0x453c676a1cc9a4808184a0104674d698b0d00090d795720088c3392b9c004119915a5f21200453e276c8041214f69e3264a29201c612a337a4806184a3008c74c6b82000229911a5c63004874cab8b040339102b64a1008a440ed9b80c8a4807184a64669201c612804309537c52c89df34b00458d4c100909a4ee1214033e6d2c440520d02b66e10110338ab9b002219d34adb001882449ed5c08c03a6958cf1010c2545af4cd636cd30011c72015264469718041299179d332018e3406b921d34b080508d00118e34172408c023a131ada888d337b00451c06111938a56e48d738b80461c034c5ec01147100c8548af8b040341122b5ea1008a448ef6c00a1008e8a4ec100c884cad7a840222133b56e008c45492f6c18403a6958cf162840242693b8806495119de858d336c006794068388c1a66a88df34b0065962f3cdaa009051010674971612067004a9b4a82018e3417240804332511a5ea019c012a2d2a002411937c56603cf16a80241404508d06cd2e201cc548f1408d07004a9b4a88cd2c2014233880531d31a6069452c2014233800208d06ad2e9b92c20142340003bdaa009050000b33069200046095179d332004c3392b9c0023208a7c66c0308e34172408c4031d31ae08008ca232299b944049911a5c60100a6446971846039102b64a3080e64ca98a844029103b66e2018a121f28188a0325119de8010ce64c698a802311528bda85100c944677a0040315119de8000076a80241400020cc1ac8001046649317a8006bd02200cb000697b00451c04121523be2c00002338ab4b0045090f9b4f13080874cab8b046031d32ae08024717b00451c40311106cd6e3081074cab4b04603a132ada850082445af3ce6f8a880408cc0114233a714b002311537c52c93e2a20102332291cdec01147009002322f3a9919a880408ce1100a448ef6c044022133b56e008c4545af4ce4f6c502200cb0008243d6d3c6706bd02200cb8c9ea20102332136bd02200cb041af4088032e127a880408cc041ea20102331938a880408ce945ea2010233080508d06cd2e9b22a2010233800208ce5c52c9322a20102338001008c4bcea6c9f14088032c0003502200cb,
  0x71a13009a851006129d02a24c01142730f34c102848065b98450912019b071004509933c52e100c8239709b26c724808184a100d02312e928404188a7ca2c93a083306b20040510c87c9b000a080196e61002428066c1c4008883322a9b8001188a7a22c009100196e6104a01208699f212006829c464a0a930482bcc064c04719424418474c065c1020104a719a884a0e934c82a8400388c30a4a440c0838482b64a10148230f19b8043098e5c13310110228ef9300a830482bcc0011910196e4080c011c65091033802931245c004119506a1f20088c440ea93802228ce4b270031c92020612800011865090e7424d120ea2000411a0a6a1f274e083306b2011093c4a3b08074a083306b200046384a3c64803a0d120ea200041214c819d212004839666c8ce00a0c4917201046629e88c880648465ba0803a083306b2018e012065091283a483306b200803098e5c133001cd120ea20000720cc1ac8064a0e010ea409020120e599b220046541a87c806009cc4917000806429c46400883c4a3b0801208082a4c3bc044094f9b4f11208083e4a3b64e8accc1a4807426b3306920040410d06c96e03a2b330692022d9acce1a480338029b1444c64f540ec01123138068218454942201119b0ef010c25326e4c402510cc8cd2e0088042a2c3bc480120e61973010c25466c4bcd0009cc511338bd523b00448c041198a821f28ba6b330692026e8accc1a480001eb33069200801214c819d201046829c86cc482026f828ed0110282a6d3bc0c83c043a902122002326f3a98e9a4808184a3004464e295b8460410d595f20184e64ca98a806132512a5ea1180e82d256c8c0111917a573600823426b4b840311528bda864e29201c612a717a4806184a945e9201861280402a0f19da8100864416d7c840311524bdb0024715b80669440219d34adb0100c4449ed5c00a249911a5c65008243e6d3c54404a0f19da8031c4548f1409f13cdaa009057100c9a4e35c1424008e9c4ec7c9b13a80448e327a4806184a0104a644e99b8003004a7b4a8]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17600 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17601 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17602 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17603 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17604 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 5 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17605 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17606 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17607 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 2 1 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x384680708b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17608 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17609 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0x1d23743a46e0748de0a10f00a4c58149890688980c91c019237c2f8d18508770a10ec12c65c2098a84131408262e064bdc1c44b03889707112a0e2264187e18293130461ee064bd80984f00c79a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17610 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (40, 0x2285c4450b548a1751089a42081863fc61c7804c0e8bcf109dc8213b8842770884ee31711662e22c85c4588e417b1426563746f868467084ee6190232213b945a4268ab1211884a62e22d05a4260ab17e109dba213b804276f884ede1426542643043f88c88c0db12044c230374423b007f11b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17611 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x4e29949254413821626e15a4bc2889212091b0a8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17612 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17613 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0xa784814308f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17614 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (11, 0x5c2db8b85b6179c7f2e16d65a68fcac18395830a2a623a585208ac1841531df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17615 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0x1d5e013494c0692984d252f9ccbf321137c410310cf8e61c452937b9846d68a0d6a4d1a41ed33e21e65270cc406f9809d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17616 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x9c5f61249ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17617 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 4 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x1db08b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17618 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17619 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0x9962d132c59a658c34b2690945b9d26e58241a12191292845b8d1d951960bb24691528bcb7110a26219b0f422dc87ab3f902eb5a0a96340bade7ea560187e3831b8c3e62847ab3f4f385e830b4d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17620 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (63, 0xce7811b5499b763ec6bcb9edaa4c1b12e8add2c45ba5aec729159ce40a0516140a2ccce6a8199519b2da386bcbaad4a98da461fb44a8d6893a4ce68f199518b2da3c64cbc6c7075d8b50db0de36422dccc0b38d7ee57a91e393f5298845bb17b1d52f5a76422daa885129761f0a116e25666fab9735d6f06cad712d422db4883f1510dc52ce9ef589874845ba95ca532b337b55933ca829cd505faa989bb523c6c882d2d3d18da8acc85016b89eac81391f4a68066)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17621 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 5 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x1f311b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17622 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (34, 0x1f4a543e23eb7ecb1eb74b218e527b1ca537d2186f42729f11f53dcbee7a13a4f231058e0f2b1c1e17897e0f12fd5defb9afdcc176b1baeb689dc39b6ba710e733432886e21ca4e0b889c970e6d8df7e354017fb7df8c5016b2df7e2d405af37df8a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17623 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 5 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x9962e8b4d53219b3e82b1bd036b1a0185abfb0aa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17624 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17625 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (26, 0x22659ac541c3899685132d2e265a3c4cb4d86b095084a9e1ac24c409622b28bc56515a204b315945085bb11084aae1cca1c357c819022f0b761a109548ab17c4405e61fc7720c3b041879a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17626 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (43, 0x11004a22009c44013b9d074d1004d08a1771142dd2285e737310a5459bce65844a2d6b1507466e86f4b49b8951665358f026413fcc009d978a592d26ee5459dc35851942058563f50ac7e7958fcb2b3745277de8acdcf4958f891b1cb23639a3589e4830fc8b04f31f6b1238d0b959b988d6437190918f98ee4580dd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17627 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17628 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17629 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17630 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17631 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 0, 2, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17632 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 0, 0, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17633 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17634 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 0, 0, 0, 0, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17635 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 0, 2, 0, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17636 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 2, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17637 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (52, 0xa40d23481a42dc07b5c8ce6b90809710b06dc07f528695a40d256c1a3ed437859b165b362c566c58ecd8b0d5404fb4070366c592c891e58c6afb0243960486ec090d58121daf07c1511bf69c91453922aa724535c3c6e9c916d3922cad02934e48aeb219755b1e7aa80bb52023aa23bbd39225a7244f4e489a9a0e9528685a40d0746c2668817ed0c071a001d93f00c27e0194f3123)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17638 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0x68c3a1d18747a30e97461d168c3a4d1874fa30ea3461d4e8c3aed082218f0b873b032e79676cec0db9d819b34b3a661e44cc3c8f97c47b2859d64c7bcc8ad4d8f3ed31e598635c66c565238aca4b10b6561968cc23a6d83c25701859df80ebbe8743440b5e881725f47ccbd928b79ca6aed927dd737f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17639 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 2, 0, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (67, 0x1e82af7d0603e4c7c3f7b803ef700bd8cba7a0afef4150de8334fd727479aa25f41887e6a87f1a5f9795cbdf154a7de2f83c2e5ff85cc0ef2109cd8193baf2276aea0ec46eb79ca4bad8f2753434e8e669940b6fa613bf47235e76387cd819b9b49bebd674e540cdc8bd775f75071968fe2de69c2a70abc1d3f06fb8df3803bd8dd77b1e16eea4edc3a67b72f5f52a406d347ed9e8e5b0ca7f261d3e4c7d1d7ad2bad250b54447ea5c01d4a05579ca7f4f9a2e3c2e0ca168b8f2cbf4985a5102ec)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0440
