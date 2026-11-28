module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1401

private def images : List Nat := [
  0x51ea2024c30910008ceb54936c10a7da2a2028c309127d24a202c8119914da2c2026a119d57da8a20228119937d2ca2024c3091031002449907d15684902012e662a8f1594401a70732a932880122976c9f134102012f462a4f1598401a7043aab65a2a2028e3091265a6a202903090f9da2a2028e3090d3204022a938becd04dc4626b138d7711006745559a5964da6e202aa11a0db008e9d44b6c0c84da6c202903094f1100674d57aa5916288012232a59e78da8c20268119cb3204022a16a3e4d138c0232f14ceab8d2ca2024e3090dbd22a2024e3090da59020122e62a67031d7acc833c5488da6a2028e3090db2880122326d1e70522a2024e3090d310024498fbd151b4a8a2020e3090dbca8a2020e3090d3514400af06a24fb204022a513be8da10024598f3c55315aae30268511913514400aee8224d15a8c20268819cb9d944009e68228d6da8810226711537d14400ae68224dbd248101e66115105248101e661151008cea58936c10aa494400ae67220dbca08102866114fbc94400aa67220d1598401a705baa935142012ee4b27132880122d26d1f1159c6012aa8b2691308033a705dea96594400a269228f95a88101e6611516204022a513be9734902012ec8aa8f95a8a102267118931002459947c553040c2436f2795753da7562a240090f7da8a10266811890288c9c6c919df4140c023aec9a6ab038c2442cd2aeb331002451927d9511180465a134d5cb30804552167c90d9d2ce3022251189138c0232aa8da698da8a1026671189bd24a10226711890524a10226711899daae3022251189910024598f3c55503e86121b69c4ab1308033a775d531055847267758cf141002559d13cd953308012a747da299808eadc4b6c0c83204022a568be8d059446468919df232840232934c6cf3d233b29e40090d0594464e8919e2f459420122eab2670204693697595f1138c0232b68a66ba808c9d8d17a84812880332934c6cf310024518f8d9533204022a517da8d31002449977d1510204685e8b2b64f1cd35b32260114f95102011ecb2a27130c022a747da2905102011ec9aa27a5902011ec9aa27bd102011ec9aa271100674d498d99431002559d14cd950308ab4dc71a6b0008ce9d48dbc10a008d0adc8d7c90a11006659117d152100ce9d911a308a100cead9138b08a7008c9d8d1a284811804559d14cd950204022a513be8d11006651177c950008cc8d893ab90a008ce9d8956c10a30804551d76c910100d0ad9534b88c61002452cf3c55311006759534c5945008c8d853ab8c85008e9d8556c0c811804659135d5d042840232933c6cf9204022a913becd,
  0xb91547c4099b0c260804559113be9231002449506be96a11968cc095b8c289154bc80f6a046130c022a8893ef1b1152abc098b0c212880332514beb6a11567c4099b0c2020467560b2b6f211006659514be9279154bc4099b0c214586012e892a8f15186012e882a4f130c022a8884aef3494400ab6821af35a08102546114f35608102566114f1518401a70b39691598401a70ab9691514401a2eb3269a8048858877c94c79154bc80d82046810024494d3be961594401a2eab26935248102ce611513494400ab67220d15a6c302904114f15a2c3028e411528a04022a933becda2880122326d9e71598401a6883aab34902012ee62a91159c601268532913518400af042a4f9808eb544b6c0c8328402328e4ced132880122d06ca8f7598400a6642a919808cb50d17a8487008cb50d1928485008ca58519b8c85008eb54536c0c88d18400ae642a4f100d0b4d554b88c9d98400a2642a8f0518400a2642a4f8d98401a6243aab148c0242ee4aead70090adc4b6c8c811804755135de0d30804651168c94fb308012a687d2270008e9d44b6c0c8100d0bcd554b88c22ad38d00f6a0465008e9dc556c0c8ab276509c83009000954bbcd12b5126008e9d44bbc0c84594201270732a702880122326d1e7b51ea2024c309109d52e202ea11a0d7d6f2409a401a0b1100674d554c59611006755574cd9111804656134ddcb008ce9dc956c10a6dab040a64019cb8d9ea2028c309124da2c2028e309528cd2c202aa119d7bd1ea2024c30910]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56040 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 0, 8, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56041 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 0, 1, 2, 0, 4, 0, 0, 8, 8, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x4c682164bfb162a7004c67c0e63cc03d4d00039b404c6bc04c6a903d4e80039b615e3d00e63c915e8eb14d15d138771128c54110af6100d920f0f2c08129d075371069bc00546bc0e63c702c5f00d8a0d0c02a20039b20b07440a85a109878008129a07536f069bb80546f904c6e003d4bb02c5c6016fb20037b7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56042 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 1, 2, 0, 4, 0, 0, 8, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56043 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 1, 2, 0, 4, 0, 0, 8, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56044 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 2, 0, 4, 0, 0, 8, 8, 7, 5, 2, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (32, 0x2109ed209d28209d2d1f2fdd1e95a70520961e959b1daf0d1b1be01b1be31c9b561b1bfa1b1bf81b1bf91b1bfe1b1bed1b1beb1b1bec1a8b7d181ddc181ddd171b89128ef1181dea171b8319015209872f181de5171b7b181de3181de4171b7a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56045 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 0, 4, 0, 0, 8, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x2a2e1b294b972868db23a52227d5c526592825654c24d7041b1bc922694a23c8c8226944)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56046 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 4, 0, 0, 8, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (20, 0x31b8062ded702f4a9b3061d02f269f2dee0a2befd82e60012befd42ded572befd72565972565682565d02debf42bef6c2deaa82dea8b2ce9582bef6b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56047 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 4, 0, 0, 8, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56048 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 0, 0, 8, 8, 7, 5, 2, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (45, 0x2befba2befb94263162bedc72bedc64263352bef6342635541b33029493d3e711a403b743fe1712658163e716224d7053d2ab53cd9122269453a98053b20163a980c1daee604c58938260034633034633139ade83825ff04c59437c59f3690b803d32e03d33b35649c128eec0752b834632f33048a09873032c5a632c5a532c5a432c5a332c5a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56049 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 0, 0, 8, 8, 7, 5, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (15, 0x4b28244a6a56442de149ae0e48b17e4320a04729ab46b617451cb146b62946b61e451caf442dee442dcf431537)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56050 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 0, 8, 8, 7, 5, 2, 0, 1] 4 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (36, 0x533fce533fcd451a26533fcf533fc8533fc9533fc7533fc5549a5e533fcc549a39533fca451a2452991751192851192b51192c5119254e922a4e92284e922952992052993c52992252993b128eb45119225119235001364c92154f870e4d12334c92134e92334d12344c9212)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56051 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 8, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56052 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 0, 8, 8, 7, 5, 2, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x5aa2f1592e1458b33556956557a7d257a77d56a0af55272255273d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56053 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 8, 7, 5, 2, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56054 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 8, 8, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56055 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 8, 8, 7, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56056 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 0, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (44, 0x6f39ba2a2dde6ee2b828682523a5196727226d1f816c679c6be7b86aedeb24d72669241c68b9ba68b9bc67273d23c8c02269436613b3209d29209d2e64a4031e95a365a04764a41a64a43464a43264a43364a42e64a43064a42f64a4311a8b3c63a2f76234d0611179128ee160b4d05fb4795e81d85d95965d959d5c9f7c5b9f775b9f76)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56057 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x2f26966aed686aea8070b6386aed696aea8270b6436aea5371c28e70ac50)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56058 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56059 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56060 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x760b4875a1e9741eef73459c729de0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56061 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x6be7c36af11d24d727670ef76c54273cd90f8a573a898e5c3a98028820f93a980a8733d864bb9264bb8e64bb8f3825fd64bb8d64bb8c86b2d83825fb64bb9164bb903690a663bade60bee960bee8128ee760bee260bee15e831985873560bee560bee360bee760bee660bee4848d8a670e1482e2c98147fc839a7f8147fd7b457882e2b582e31b8149267a08937b46338149278149198147fb7a08957a08e77997ad7997c87997c27997c47997ba7997bd7997bb7997bf7997c57997c77997c68097167d9de77d9dea7d9de9128eaa7d9ddd7d9ddb7f811e7d9de07e87187d9de37d9de17d9de57d9de47d9de27c05bc7a064a7a0ad17b46497a0ad37a0af179980279980579980379980779980a79980c79980b7896697715da7715d87715d9),
      (25, 0x47298f8147de83983681490e8147dd7a08038b973c7a0ac07a0b1772be3c8b97412befb08a573770bfe42bedc48a573e70bfe78a573b70bcd041b32d6ee2ba6af11b403b7d898e8d6c5315)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56062 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56063 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56064 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 4, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (52, 0x2f26982befec2befea2befeb2bedcf2bedcd2bedce2bef6f2ce93e2bef6e2a2dfd6ee31f28682623a5308ee7e46be7e18d726024d74368b7bd23c8d0226941209d27209d2c1f2fc71e95a465a0561e959a8733db68b7af68b7b168b7b93825b368b7b568b7c486b2db3825b268b7b468b7c21a8b5a623eeb623ee25fb540128ef2623ee95fb5498c82f5858734623ee75fb548623ee5623ee65fb544)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56065 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 4, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56066 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (45, 0x2befc62befc42befc52bedcb2bedc92bedca2bef652bef6441b32e6ee32299f30f403b778ee7d96be7d498f39024d7448ee7d83cd9162269423a98038820fb3a980b8733d904c58a3825fe0e63f397e81886b2d93825fc04c59596673c3690b091d33491d33e91e7e7128eed93533e95ee739484ca85873693532a9250c891d32a90749c8f6106)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56067 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (46, 0x49ab0ca4a03a472991a3ed66a3ed6aa56b77a2688236b1b2a4a5c92bedb32bedb12bedb22bee9f8ee75e6be75aa3f08b24d7429ce4bfa3f0989ce2c7a267fa8733d5a0c5393825d9a163139ce4d886b2ce3825d8a0c5619a45c49fd2aa9ee3299fd2b89ee326128eb79d533b9ce4999b84789a459c7e87199a45a49a45a89a45a69a45a39a45a778966a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56068 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56069 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 0, 8, 8, 7, 5, 2, 0, 1] 6 38 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0xaa4ab9aa274ca922e972b30472b335a8a6e3a7e329729de7a6e747729dfe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56070 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 8, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56071 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 0, 8, 8, 7, 5, 2, 0, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0xac39b456993c57cad2ac39b8abb9b9b0164dac39b2af9215ae8838ad861dac39baabb9ba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56072 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 8, 7, 5, 2, 0, 1] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56073 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56074 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (48, 0xba9f96ba9f97ba9f99ba9f9aba9f98ba9f8aba9f8bba9f89b491f2b91e79b91e7ab91e7bb91e9bb91e9cb91e9db81e9fb81ea1b81ea0b60e06b60e08b60e07b60e09b60e0ab70e03b70e04b70e05b60e0bb60e0db60e0cb60e0eb60e0fb1063bb1063db1063cb1063eb1063fb50637b50638b50639b49225b31598b31520b2966cb1065db1065fb1065eb10660b10662)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56075 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56076 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56077 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56078 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0xc38630c3862ec385b4c2062ec20630c18658c08d9ebf05febe8643bd8644bc85b6bb8632)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56079 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0xc1865ac98645c18652c68e02c68e01c68e00c81cd9c5202ac79604c18651c68dffc52022c68dfcc52009c48ab9bc85b3bc85b2)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1401
