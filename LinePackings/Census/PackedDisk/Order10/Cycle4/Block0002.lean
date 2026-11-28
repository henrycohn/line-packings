module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0002

private def images : List Nat := [
  0x93e0d5080449dc08199258d2450880849e76a0102284674da8040482326f3a84e4400464d666188074d235c00a3088e9a62c0098433a6b82006638044c542128044426d3bcd0009cc9a4ab00102541e7610022015079da81200483a6d3a9c68300254d2420150119d36a0806284684de88b5e79a840224001188a83d2c019cc009514900022846745a80080443a2d3a94292004745a62014c121f3819028380464d66018027322b2a00243804645660104662a514b8003300253d24001a77a840224041214c944ef33040939654c502740065cd8493da78a84022440510c88366e008c0439656c002220cc9456e01840639654c402510cc8a66e00880429e76c1422011279db00384622a514b08a1019279d31120045426d3bcce10190595330104662a4f4c4482020a79db3010c2532297c8c0238486ce2a100883397193048801c6595b201182521e78c984049513bd022004c3392b9c0ce830044cd4230808834ab9b84603a0b2b648008c8229f19b0c020a086ae6e10086441af928c01120e5b6480118a121f381802401c6595b000940419a57c0003104a7b60800948019b171004031513bd0200086121af8a8c0111cc4ae70100c4429ed9c202401c6595b200082619697c006038482b62a000443312b8b80a240486cdc650082821a77c980219d058d3371a00611235c8023288c8a66e610137246b818067088a8a66c011823220b9b8507200464d66009043322b9b8024014461df0039860095149050438065cd843081072ca99b0061388c4c64a02050228ef9b0440290f3b67064dd1224ea100002094869df00104663931928480120a3b66e0104853cf1931f269e292004a0008a121b1718805304684de8000cc0112f50902838065cd8401802720ab8b002438065c584000462312f82a2d79e692004a00804428ed8b80069de92004a2300a944e34b880628487ce06008868396d92080540486cdc62018e341724084a920066c5c40114c11a137a0024188c8be4a011861224f8a98403a6919e2a12140819a57c9c40418919e6a71a0c01133508067104a8b6480090a011d16980e600c241570008c45322f92040222126adc61220e0197361006730044c542,
  0x2004833971930041190e9b60a00806229ed820480188c8be4a010464396d9c20e1200464d661280433a6d8224d79e292004a010483397193002301914956e50880645277c848010cc8ae6e010c2645697c802710d05b64833840821a55cc80639533c5022026c544ef408c0838482b66a33040741654cc02610ce4ae70120c074d656c0ce101126957001102941a77a80440a1369dea01102541a77c804828486cdc6610c0741634cc04730d05c902408c074d656c193338025452410184544ef9222f49e6b2004c8ad239b880334485400474da602d238b880334062384a8cda8001847246b81804338486ce2a009c623131928c040a0d2ae6e0104a341b34b8028208a3be6c1014443ced9c106101d0695730300471a0b1a4043018e58d3112152011d1698ce648044c54212080532277c80c338025452401880645235b9cc0120692c692024a644e34b8065088c8a66e71880931235c206201cc48d727188064d235c04a30110695f26480471a0b1a406201cc48d707c5a79a84022480828486cdc6201cc34172409b179e6a1008900948011d169a0a2024f38d2c008ce22a336a00f48e2b3008c331d3009514924c2020a38d2e8a5639b4c0239c6640044cd421200692a2f2b5cc3400254d24010c274d698b0001208c8bcea5408093ce34b18674c02545244c5639b4c023804509913a66e2004a341b34b80f69e2a1008900888332335b8001188a7c52c0288083ce34b1a958e6f300909a5638b4c0238043098e5a6328bd239acc02300958e2d3008e0284823a713b004119526bd310088a339336c14c2025138d2e01048532713bc041198a7c533001237acc0230002014f38d2c120c0839656c804309928a5ea12080929e76c0044095279e2c12080549e76c0cc748025452471840941654b0046284684de812910019b371040419527c5840098622a2f9226f69e2a10089708c084d656a040511127b60641840849a55b9869b8044c542130045224f3c40e230c244970008c0441a57a8c800a0e9acad0088a33a336a006101d05952c00144121ed81806101106956e008c0839656a002301d1595a8121d00197361193011c682c69009c6232698a804408ce9ae2c,
  0x40950011d3699f248e2b3008c01046521f19b000120065bd8450804419af8c8c01208a7c66c7c5239acc023080128c86ce2e00046221af8a804119486be32008065112f6c04a01106835f29b5e78a48012806102086956e12006511917c95201046835e8030462224f8a9422024c89de80308a121f3818500190453db2010c263a698a80a01046835e8010465224f8b0000104672da8000462220d7a80411948835f2200c2532297c804119106be4a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (27, 0x3968d090fbe090fc209db7809db77091b8408cc3d08094707dd66051d0c07207406c2d8051d32062f0405da9b051d35051d3704d36c0424750396b8031a9e02f2500232ff0194a5010c3c0083a500329e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (26, 0x90565080116090fbf108be110088e0fcbd407207306c2d30f6ea40eb1b40083a40396ce00329d0e4b2f0e42e00902ec090b450db0b40d07c10d07cf0cb2fc0c317b0bb1be0b6ea70ab19a0a70d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (22, 0x1a0944191c7c19c98d191c801403a918d9741854aa17dcbc175ab9169ab61643ac15ef0615326414f2a11407d313102d13852213148412c890120bd311aeb51171bf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (39, 0x26489126488f275a3126899f26489025d08a25dc5725d084251c3f24d08624cbe22416d71c48c71d503323948823453c1c48c61c9c6622ca86222b8806cb2d060a7821dc6a216baf208b4020719d1ff4241f33121eb37f1e33451df31b1d4a19130a14130eb81c85021c48c51bb19a1b72fd1af1bf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (6, 0x2a6f1329cbf629052a28c9cf280bf62789cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (14, 0x2f80952f07c32f07d52eaea32e1ac02df1c32d42072cb0ed2b0b072b0af82c42a52bb1d02b0af52ad47f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (2, 0x300bed28c9cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (26, 0x374fbf374b4538c88e3856ce37456537c1163742ec36aea72eaea43671be35f29d3571b434f19a3343a43460733382d33382e0338b2f3347cf3347c132f2fc32717b300bd431cbe13170b430b0d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (22, 0x4183ac411cbc409ab9402f063faeb53f19742ad02d3e898d3e49443d88903d43a93d47d33cdc803cdc7c3c14aa3bdab63b32a13acbd33a45222ad48439f2643931bf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (42, 0x4ecabd4ecc072f80944e09a04d8acd4d50e94c8a7a4c56774c56794b81664b42db4aa0644a6375492ea049827745632d492ea1479a5448ca1348ca1248ca14481e44481e3a3d47cb479a2247168646ea4b2eaea2461d643b329243b23543b33445f4343acbd04563a42ad48344d9fb44310943b33343331442f1e44271be)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (41, 0x2f07ae2f07bc59c11259566a2f07cc58e06d585e44585e47585e48579c5e2e96862e968757329256c29256724255f0f555f0f355f0f65142e054e0735142d353c3a45565d75142e554e074461d0c5142d853c3a5541c6653c3a953737f5142e852936f5142ed5249df51dc605142dc508c3c504c3d4ff0954f7094)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (25, 0x374fb8374b3a37c9413696cd37456437c1153742e43696ce2e968f5671e435f29b3571b35a319d3343a22e968e3382d43382e1338b303347cd3347be57329932717a508c3430b0b330b0b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (75, 0x338fb461968c3347b061968d59c11059c10c08011059c11161094560dd3660dd352e967b2e967f41839e4b42d72e96764916744916774916795dd69a4a929a6016d72e967c6016d62e967d2e967e5732915ff24f52936c4916783b328a5145645f411553c39e5f410d5145655f41165e81665e711e55f0f45142e45dd6765142d74183a15ce0655d40eb53c3a15ce06653c3a753c3ae5142ec5ce0645142db53c3ac5142e147168e5142d453c3a25565d25142e754e06c461d0d5142da53c3a35c16a653c3a83b329a5142e95293745142f05b949654e06b5142df5b56ca5a9c6a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g105 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g106 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (18, 0x4187d765db8566253465db876563e665db866563e164da316463ed63da3a3cda9f3cda9b6354aa629c3f62731b3acbe33a45262ad47d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g107 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (22, 0x4183ae411cbd6624e867af894caf062adc022ad02b4c56943e49433d88913d43a83d47d23cde03461d346354b0411cbe3b32a23acbda3a45232ad4816772a066f312)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g108 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 10 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (6, 0x68d2a264640363da9e6816966463ee63da3b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g109 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (70, 0x681674730942725d3372af34681668725d3271ef0471568f716ea468169570aa4e70aa504c56744183a74aa066706fb86faf5d6c9c014563754c6ea02adc012ad02a4c56953e49423d888f6f60663d43a76f69373d47d147168f46ea4e3cef34461d333b329f6eb47e3acbd74563c22ad4806e29c266f47267729f6df3454c56684187d14aa9376c2375682ea06c902a6c94806c23c26d69c24563fc682e9f6c947c6c23df6b9c5d6b488f6a8bd76a8bdd472ea446ea506a2f04461d3269b3456934723acbdd4563df2ad47c51dc5d693470)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g110 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g111 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (39, 0x4ecafe789c02411cc0796a534ecc43636a252f8096768278796a5175c9ba751a48789c01411cbf779cbd7824e8768277779cbc751ab94eccd375ca784eca86775974765084764be0540bf2636a1f2f809776827b764bde75c994751a474d89dd6794ae4c89c074c9dd74499f28099f73c9c04c8995)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g112 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g113 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g114 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 3, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (16, 0x7e050b75cecc5a8a8b7dc0a67d47d57cdac07c6ea34331c37b82077b70ed7a9ac87a9ac075c50b5a82447a423479808b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g115 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (12, 0x80424453c7d5804a8b4ff09c7f822d7f408b4c823474420774422d7eb0ed4e00a64c8140)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g116 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g117 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g118 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (44, 0x788eb6838ae24d82926791996785d374c292885e4886a3fc87ee9f481e4887324283733645f45142f242851c5e78947c86a3df851c5d865b866363e185c27b851c608482dc4ec53778947d84052683733783829d83723882c2ad3382e882caf38270948140d228022d28020773c23481f0ed2780c678947f2bb11528030e8140d58080d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g119 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (44, 0x338fbb6196730801118dd29b8d47b360dd672e966a49166857328a0eb0f44aa06d53c7cc5ce93753c7d153c7d753c7cd53c7ce8cd4d753c7d23b32995e717a5b56ba8cc3793382e9338b3f8c30958941998be29e58e9398ac7ca2f07ca8ac7b4585e3a8b5a228ac7cb8a1a0089f10953c7cf53c7d0894a1953c7d388b2fc5e717b4ff09d)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0002
