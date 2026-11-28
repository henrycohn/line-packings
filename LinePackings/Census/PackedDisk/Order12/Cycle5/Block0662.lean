module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0662

private def images : List Nat := [
  0x71200ab14245a6750988200d48c9f72018e408d0ac97750ac8200d27c1b5101065118eada710104c33ad48cd2bbc9f46a04a200d02018650910acaefb4eae1a586011511008a81914bc9ed00046611d0acd690100a73288944e3008c48224aa5ded0008271a08955ab01182b38c8942ab3009050912bd1af100ca71192bd229011c2b3148952271008871a12bd5ab000c44094c9d22f100c861152bd1f100904819cca5a6b000c27118a95229509163008c8ba755090c3008e9c2b723a00ab14245a67259c09b14245227041c49184ab228d656764b88a100d095db45c0c81008e01844941ccb552b008c44298eada7120154309127c1b70094c3008e9c1350008a309148c9ed0100e53270aa467201cc3090a9d237031427120695aa98008e11a554dd6d0184483acca4d2b71010532b2ba46701a044094cada6f0094441a0e9daad0188274248a5dab2300e55a70aa4672300a75a88944e30008e11a134d56d2018e11a134d5772018a309148c9f7008c4b410aa49ed00904b40cca3a6b001c48184aa224d0104c819d4bcd2b00044819cca4d2b10106a288eb3271611c09d9424522700904940ccb3aab23140a59c684d23231c09d94245227011c09b14245227010cc409569d22f01140a31c684d23008c822a926ddf100888342547ddab00888342d27d5ab00886442ce9d56d51014309127c1b730044441cc9daab3004443a8c8de6b0184c411548c9f7100c47410aa4aed5100c309148c9f71008662910acaef9a6a35de277b0800100a309127c1b5100c463a0895aab1008662a4885aaf61140a59c684d23100865220e9daad15948200d27c1b50288c408ce9c2b77008665a08955630184c411569d22f1180822a926ddf111810222555ddaf3004e442cc9d5651100a322548dded500826524885de703a049184ab228d51016309148c9ed0100a309148c9ed8008663a48a5d63100ca8224ca5de522ac0a31c684d23500827328895e27b4eb15b8cc2004800946611d0ada690008262a48855e7100c87424aa5da5008c47328a95e291200434a8a8dded20154408cc8ba772014c408ce9c2b7010483328a7de33025636d6678b88000806229126d1f10008a408cc8ba75300485118eada7101142a31c685a69100ce61148952f11008a619c885ab30080622a486d5f103080551c684d23000464114c9d22f40a543008a7b2374d5636de678b880508043228c9de2f65880551c684d239d5235de277b0807308055a06955230104642a8c9de2f010c28398aa5a69acd235de277b080201cc8184aa2257010464298eada71000043090a8c9ed0104a419cc8da7500080531c684d23,
  0x71ad41008c4aa132014c119d14ceb72280ca5a2e9a46771ad00090b2b6b240a50019cd2aeb612250200ce5b297009065118eada719ac69ad9d161006100d0222555ddaf1328a200c87c2d312a88200d06bad39c4e9bd18b710021224a3008c8bad5b100c5522e9a467322501008e5b2971008a322548dded9a471ad98f51006819d50090b2b6f2b2471acd8f510069ac69bd5d161006819d20090b2b6f4019d00090b2b6b271a161008c4aa5523140b3a069552380917019cd2aeb39a471bd58f5100641a120094d2bef480912019cd2aef501a0e1008c4aa5502471acd8f510060094801a0f2b6b300910019cd2aeb3100ca232927de29100c822a926ddf110088342547ddab6100e55a70aa46710088342d27d5ab0100c5522e9a4670004623a906cd691009033ad26d56912250200ce5b2b71011222a976bcf1008ce51196acd312019612a934c4ef800d223af46ac69040c27118aa5a690388281a48a5dab1328a200c87c2f312a88200d06baf305142611c685a691490a3008c8bab7bd66c4b88a100d0322501008e5b2b7142483008a7b2d575a00611424526710154322568bcad0088e41a169d56d01a120090b2b5f480a57019cd2ad3541a540094d2be362280eb3270aa46790a90019cd2ad37a005222ad06bce925140b31c684d2350054232d27c4e910112342f47b4ab000d023ab26ac6900894332d27c52b001c6200486aa51000695cdd161006000714cd8f5100650994200c87c2f350988200d27c2f52024a408cc8bad540952200d06baf5010ce129974d6714d4735ddd1610069dc695d5d161006302027118aa5a69010cc12ad54ce2f102064114c9d2ef04ce98d18b7100200a047198aa5a694d8735d5d1610069d8714d58f5100650284408ce9c2ed50282611c685a699dc714d58f5100603844342cc9d52b0098a200c87c2b300948200d06bab300244408cc8baab03ac48184aa224db4c714d58f51006919101008e5b2f5aa4735ddd161006201ca309148caedacce98d98b710020090a3008c8ba75201cc3090a8caf52018a309127c2f5bcc714d58f5100601a044094c9d2ef0114063a0695523001c43090a8caad00a083008a7b293019101008e5b2b32014e11a134d6ed9d4714dd8f51006950d70090b2b5f10004a71192ac4e96004a811d4bcce90098a200c88c9f500144408ce9c2ad00142611c68526901882b3a08955ab40a92200d06b977008869220eb556d0088662912bd1f10104e532d0acd2710146611d0ada692018271a0895aab2028a408cc8ba77]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26480 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26481 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26482 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26483 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26484 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (44, 0x33d3e19bd3f1a96f20330ec031d6a0716f11b37531a8b11198d52189af00c6ef90839a00c6cc10839a117052d0f014316845915808e1445e213507c1292b11112ad1084000f01420e008d0b5f9f0839a20b5f9c0839a4030d510db76b0c6faf0b5f980a1aec09376b0839a3070b0f06ccc6053a84044dc1034e4f02000201c6fa00002a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26485 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26486 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26487 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26488 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26489 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0x28c6ab305f902f8d462abc062e63b12cd3dd2d0aac2b8df82abc072abc0428c6e12cd39c2b8df72abc0529505c28c6fa21d4d124698121d4e9275d671d0f5723538f264f462502e12503d42469801c878223538b224e1421d4bc2075911f538b1e836b1d0e1c1c8da2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26490 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26491 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26492 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26493 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x3d0b123c9a003ca9063cbc113a061a3b92553a05f5321ca13927f43831e6321c7c37a706384e93321cab321c8937caa9362fad322fac35007a35008f340b0f33c5eb321ca8321c85318782)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26494 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26495 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26496 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26497 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26498 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26499 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26500 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x41bc1a41bc02401a793f196d3e9996)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26501 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x493c1a48cd94435040479a79044dc5464ee145cdc54483cb4363eb4203d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26502 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x493c02434a70434a7f4e19964d996d044dc419cd93464f2f19cdc345cdc74c03ca4bcb134a83ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26503 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26504 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26505 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (56, 0x5b114b45cd8645cd7e68db8568df944f0d0b575d6167e2904f0d596377b659dd6366dd6566dd6365cd2d645d6359dd656377a3575d6362f7b64f324661dadb6072094f1d9f4f32524f1da55655415653eb534dbf52ce9c5f17a55e85515d033e534dc552cee15c03cb50cdc55b39a45a724559dd624f2fac58caa9464e934f1c890dafad4f1cab575d6756698155d4e9534dc1544e4f534dc74f4d9352cf2f5183ca50cdc44f4dc3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26506 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0x45cd9277f5d47164e166dd677654e970e98161ce4f45cdc16fe91b6ee4ec6ba76c6d27447483d275048d7483d47314866d2d426d0f1f4203ce6984d47203ad45cd8f6bf63b7164e670d54170d3eb464e9c45cdbf6fe4056ee4f16b99716d3bf16c05706b99126aa7444203d269848d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26507 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (43, 0x7db9a4874aa919afac862fad52ce93199c89199cab7b1912859486545adb19b24619b25284f209199d9f199da58364f18264057b197178e3eb8364ec82691b7b276c814b138097a5534d867fdd617c5b85534d7e7e62907d914b7c5f94198d0b198d59534d8f7ae4e67b763b534d9478d040534d927ae4e179f5d478ca7078ca7f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26508 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 8 94 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x8bf245645d628c849c8bf2438a055189833e88049c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26509 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26510 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x8db8e848cd954350aa479a78044dc6464ced45cdc64483cc43646e4203c4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26511 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26512 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xa6304fa63050b35333b259a9b25ac5a63051b00f87b189c0b18919b00f5caf5cfd198c5aae6fd3a3369aab4e0eab4e3aa33044a33043ad689c7fe677a3369bace418a3369dab4de87b4b0eaa09b978ca1b45cd9099ef907164e59e4d2e70d50e70d3e4464cc845cdc06fe4046ee4f06b99706d3befa9850d6b990f6acab36aa7434203c269848ca88b24a76ecca636a2a2dc8da5bdb3a636a4a5bd5fa46521a3369ea2dc8aa104c8a0023e88049b9f8103970ee545cd809608d896091e68d55d67e144960aea960af89e4d2f9d36a366dd6499ed019a3db59c73ce9b704c9a31ed9616b899effd9616c99453b59884129200ac8fce338e3a31972d15961432464cbe9614929463b095369c9468c893046592029891823a9004e28fce2f8e3a32),
      (15, 0x545ad3b02daab02d6eae6cc3199b3a199b3f8364458264087b199378e3bb83644082691d7b27cd814b12b19489)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26513 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x7accc27accbcb68034b5003ab40027b40028)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26514 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26515 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (70, 0xd20c62d1d000cf75ead04ff5be4e06d053a0cf75f9be4e09d0539dcf75f8bae9efce6f34bae9ebbb4e7fcdeed2cc5adccb67cbca2916c964babad4f2c8dc04c59084c35432c8c3e2c673b5c354c1bad4c1c777afbad4efc354efbad4f1c66ca9c5b140c354bfbad4c0c4d5d6bad4eec354edbfed01c036a365cd2f645d64c0304ebfecb5c0304cbfe8b1c02a15c2d43fc1826cbe4e33bd3a31bfecf2c03049c0369fbb4e95bb4e6bc03048bfecaabe4e36bd3a30bcc707bb4e99bad4d5bad4d4b90f54b90f56b804dfb804e1b78787b78786)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26516 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (92, 0xea2e7aea2864f04bd3f04b1ef5079bf5079dea2e70f05043f50bcad9cb2eea2e77f36830d9d047f28c13f28a73d9cbe5ea2e75d9c9b8ea2e7eea2866f45002f3688bd9cfeef28a72d9cae6ea2e7ced145bf167d3ed1452f02a2ced145aefe918ea2e78eed3faea2e76ea2e7fed14baea2867c5aa5cec684deb542dea2e7de9a462e9a464e6a64edf3346e13349e82e82e768abdf3349e13346e6aadee6aadce6aae0e0e874e2286ce13348e581f8e581fae5818ddd02b0dd0253db0253df3345e42102e35c9ee2286ae1334a55d42ce0e84edf2aadde019ade019cdb02afdd0255dc04c9db0252dae920d71c7ed9aa42dae91cd71c80d9a79bd71ca3d82a74d71ca5d62742d500fcd500ffd4048bd30b0ed30b0b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26517 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26518 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 7 94 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (14, 0xf8165df81601f79f95f8161ef81660f81613fa1e65f8166ef99619f99661f815edf79f92f62e76f62e72)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26519 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0662
