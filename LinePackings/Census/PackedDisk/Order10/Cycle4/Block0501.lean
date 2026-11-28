module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0501

private def images : List Nat := [
  0x310026494f8a44e30213625659008c508d043d82010d043e6b13080549c989c440190a6464f0308a119c984cc20120853e4d01848231cb9c4d07300241553008ce2290d94608101d251da531002839899ac0a2304889df3308047410d9acc01220e2326b01006129898bc460111072e6d0008c508d043c060104872e0d008043390d8ac0a1200461dd10284044187794003384a2262d0204074147694040099051de93204074152694081188a8364f110064414f9b44a20112645e7010023314f8a444019c854a0d100ce8208a934c20118e4426b31002731528a44e3011064d6511804439919ac02710d09a56d2018e54d233c402610ce9452b340404299379404730d048d72935e78a46b201c23024c5452510184546693bc485400461dd301840429917940c3380241551121d0019a55ce6d79e291ac80408c083993594027188c9ad31301028364f2ac04128c883db37184082152694405110f944ed0184072150694023010e64565008c073151494ce6480458d310120e349235b5933380241551718809315148c485480461dd1010c27424d5a5422024c74527019422324f8a5f16c8a8100cb5088063a1349c022014c74527010c263a135a5f169e6a2a04020150121e76cd025400461dd37c9238acad30080730d048d7293da78a8a81000f69e2a2a0400008a121e76c44a44006795b38a5639b4af300066380458d31730d00090554c0411948935f100048019a55bd420110684daf4c5639b4af301027400669573011426464f3a4c01208a935f17c5239acad30080128c883db3000462220b6bc041194884daf8bd239acad30002019446452f03d238acad3000048deb2b4c0120809299179c482014c74e2701102941cb69c4a0110674e0d9bda78a8a8100405111289ded018408214f694023011072da5008c083989594480194474d9154804119c98344a3011074da5030462220b93d422024c726270308a122277cc483020e64d65140064119353c043098e82e6902804119c9834805304889df3010465220d93c0001046625cb01102541d369c001188872e0d010c2531d38a4ce10208549a5008804299179c482020a649e701046521d3834803094c74e29,
  0x62098e54910301c261112544404194474d910104c428ce94448028d02324f2014c40a4e34004128cc43e510114293110338c023942641123004e5111064c0460a4a3410f100c8611d05484022186541d3000c44099153c4850250238cd129809209033c061110e545932018a30a5143c067110264d5120142931103388060a4a3410f008c49311053c04129c644991000022010d32db379e2a2a0401008a3390d9c57348e2d2bcc020048649477c480120cc53e33200483314f944803384a626333100262a137a5f269e2a2a0405008c119c984cc0121c4545931100642a517b4440194c9452f11804732514acc40098a93e29008cc221cb84cc2011c89360b0008a11989744440190a93e0d709100114764c403308a8a5f3118046464f4ac44019528a5ed3284044991796003384a2266d04d84726271ac4c301d354525130c09454f49660231423410f3308074d5148c4c2015174d2702046549a57c444019526262f331d0011634cd2d58e6f2c4c03100274d914ad8674c02415511100664dcb4c4081188a935f1935e78a8a8101af89e6a2a040011501198974cc20121243dab000483388c8ae0a2024f434e300910230cb9be2b48e6d2bcc0121d3011476440b48e2d2bcc00288083d0d38e2d79e6a2a04011006429938bc4401912545ed13910019a55cc440194c74d3111006545934bd8a2025143ce3008ce61112544c2011d0449ab035e78a8a81000a2019143ce311804839934ac46011d36452b31002731519a4125104889ded6008e508d2445c2010c85464d320408494f694503011272da5]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20040 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (44, 0x41d6c182b88741490e11991c0ba6370a486af240a23fc195d3e3079205d92105f33616e8a22bc90840e2f02147c1447be2071744edc30963e11184f62071803c16e0745370428fa1a14982f99b86029d0be470130ab42817404caf308e128030348081168102070784680dc3b41406302147f03622a040c380606a8000d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20041 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 4, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (44, 0xa1f767059ccdc0889b529b358f6669759cccb350c966832651462c3d0c103690c7cc2fd26e431f44863eb90c7cd218f9c59535c863e91732991fe2f45b5ae8b21bc8502e90a167e56c2548a0cc95629e29d2724b1f28a03e512c7b427bc744d6888963e5921a0023e212431f3c863e8114a19218fa640cbf07f8bd8f709d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20042 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20043 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 4, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (35, 0x8859e10f2471da39b42ad0e76add46af2382148014478483a7084edc38963e61184f08181ac3c16f87454f0429021a148c2f99a9f85ca0be46c7c680010a418a23a43e33f6276de4f71ee8963dd3cdd82768e14ed5b51c85020429081a1488e99871c8222)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20044 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (52, 0x41d6e0840ad6b52a8750df57575c0840a84edc2aca5343f231e083ae010816ac4bdc3914deaeaeb4708748dcacd0794f48859dd10b3ca48a1256bac8abba890ab432a4166491426a6a92c6af220a23754edd402309dd4b0320782db1763c817ccd145a1a2872920be46a3578e936d112787cb14465a9dba8536d2a2614834b47489467ed2450a240bd047637c17cccd1b98a22f109)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20045 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20046 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20047 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 5, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0x2eca8b651d98c9142d8c0533102a562057cc40abd7c2a12f09c861e3a0b703198006a2f85435e13a0bb2741722a1adc0d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20048 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (48, 0x85a31f086e160f29a412a5580d75d02437df05ee406bad7f94defd40a9fa815bf502d7e9d6efd3ae1f6e1fbd9c577c17c4f64211ec8453d90867a38d4c929e1c4819bccb4078575eee2a19d675c3b56d7759428e82319d0463ba08c56eb8cce7ae21c8596b88a195f0a78e15221bd98db745026de68ad9cc49ad8dfb5737f696848d0cbf59d8ceb3719a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20049 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 5, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x922d714b50de90819c64fb48c9f65193ede327dcc64fbb8c9f7d193f0a327dc464fbf8c9661465b2632597516cc78c9671192cfa3259fd0ea1d8c9689192d263259d464b45a0ad3b192cc67d5d7c64b40922d953d334dc2a1bbccb319d2d3aee2bf9d675bce969a759427385b966e4a44b88c6922d4d245b25c85974d14d75f0a7ae15276259513b854f89653f12ca826793244b29a89653912ca7a2594dc4b29d96a534eb284a624a44c493f97118f2d4a6e563d9ca724f94e4a329c9424f8d9c9f1b4922d7522463e442e548029d8c9f751e1eee327d9bb8abd759d6d192cbe395c4464b2d8e4789192cce3259e450af38d348b192d06325a345c53c8a294b12ca85dc29bc4723588e46d11c8e21e1bcc342ad),
      (2, 0x248b5b4916b7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20050 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20051 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (40, 0x8119a75172f60f274412a53ad544b02310df05f056aa1f7f97e4fd7005fae01561974a8b97f577301f0842408afe81150cca29e2a2e5e2e5ab98254a2b96921944dd3e0bde5cb48eca2652aa13bd54278aa84f753025aa604bd45cbea7d402f82f9aa2e6053eb9c7c21154c6ada98d5d3e0be4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20052 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20053 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 5, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x2c63e1d4c095b0012a4b1f0ebe0695700d2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20054 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (34, 0x204603c08abdbd9341530252f0b365dcfba258f604b1ebc963d892c7ae258f7d776df0963de92c7bf258f79773ecc963dddac096baa92d67c3d6cf879dc8222b581284b1f06e0d0412c7c0258f856f0666da5713f4eb6b5812f68277ecf87b59008b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20055 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20056 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (20, 0xc093bb885a5b10b4ae21694c3131b854a8a624a14c4943989289312516624a34c494798928383223b02566dfc99fbe3462e8223dd0448ba0890)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20057 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 5 30 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x4dc112)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20058 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20059 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20060 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 0, 0, 3, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20061 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 3, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20062 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 1, 0, 0, 0, 3, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20063 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 1, 1, 0, 0, 0, 3, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20064 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 1, 1, 0, 0, 0, 3, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20065 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 1, 0, 0, 0, 3, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20066 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 2, 0, 1, 1, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20067 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 1, 1, 0, 0, 0, 3, 4, 1] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20068 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 1, 0, 0, 0, 3, 4, 1] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20069 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 0, 0, 3, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20070 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20071 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 3, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20072 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 2, 0, 0, 0, 3, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20073 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 2, 0, 0, 0, 3, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x62b08c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20074 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 2, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0x18f029b1a57ae342af)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20075 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 0, 0, 3, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20076 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 2, 0, 0, 0, 3, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20077 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 2, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20078 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 2, 1, 0, 2, 0, 0, 0, 3, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0x1b869175e5a0ebcb46d917bdb7691f684ca6c8be4d826dfaf0bb75a5eeeb4be3d517bba968eb4cd23e94bded19329a026573da3867536fcb05db9bb4372c5a0e65a45cb168d9468eb245f1e44be4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20079 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 1, 0, 2, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0501
