module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0011

private def images : List Nat := [
  0x74ccca08045410a9008c119d48200471852a456963aa2440c02326b128c0221d49b60670048611548cc4e200c854aad8090e302149acad120c0239948ae60230c29522b4bc04408d4935f15008811a505b5f494004508ccab914619d300910511cc342a01224a20a040190aa3db2048466110eac14021848741759b1f1a34ea92040200861218e5ce3410206749656d1127d5a7541020128f934ea820402080822a4f3b6b003e4d3aa081008281804732695d4d00090c22a75719cca4c044c5426394404e9138d2e6008a30912ac10f342a20119254d8a2023479c6954804608ceac106831d501133509c9a44ec928402323348dd5598041450ea808a930d09090e019756104a0118833a758453579d925080464c0451848855d0689123008eaac4a30088855af9453479d92508040104a619117d6547c52364d66010043090e83573a32267540244944030ce980488289479993009105100f332601220a2426a202af48ceda45e91cd84019758bd239b08032c117a473610065804874c0454186929840562919df282880abd233b650510147a46768082341487d64c8cde91d584019600308083d233a804119ca4367582a4c202b148cef549840522919de00288083d233b404119ca442b26100a648487d60600004508cc8b9024100692a8f6c1b0a3cf2510024008811952abe2c0110234a156bd503004861153aba0663aa02266a138cca4c044c54233840241126aea023142752674c20833aa2011925459348dd55980464d440468f38d2e819951008a922ae33262011504494023046756089368f3c1440090f6d227928801204e442a022a4c301b279e0a20048010c2431d59c5506d1e792880120025110ca466e301c664c4022a0893a8d3c14400915749a7828801228e934f051002441d469e4a2004803a4d3c1440090e1221501152619020114e33233a90061214ca45f2200c2431d35c68011804732295cc48200d0549eda808811950ab5f2010466290e9d60e30048611519d502019ca232359094401a4c8a5f5ab8488180464d6a11804442ad7c931a3cec9284023e3348d955980412880331d34c68fa452364d66010043090a6522f955b279e0a2004800880321527b600100cc411509b848019ca23235909c60128c8a573010c2431d35c68670048611519d44e0198822a55841c2448c0232ab8be691b2ab30080709103008c9ac0f8a46c9acc02090a20212a3ced,
  0x229f5408d09b44883ea4019925464a202af48ced8d144049e919da022a15408ce9b448742a40199250e907a64c3008a9008ca08cb8b90d955e782880121402324233a9044048754065cd84799949804882891a3d239b08032c48746a022a4c34a8c2020f48cea110066214face1092880abd233b410510137a4676c00454846651c8100cc9208a851ce955a7828801200022a023324e40986012928a56e1100662150acdc261804a49e95c46e945346180450dd48a64c3008a1498603a9149562930c08d5e92ae6243a840199053c0454902342ad78910a90066494c9b880a45233aa91610127a46752a6c2029148cef94544055e919db2828807d5a71a404542a6121d26327148dd5598048c94403ead38d348bd2364d660100243a640199053e7148d95598048008a92046755aa12215200ce930440198e42a15981c61208cace2a008cc92888855f2755a7541020100022a08119d36c048754803324a33880131548a6602204683a6b6d613011423328e4101262a9138d2e85048700cb9b08fa999300910511f4332601220a2480c30a915952f80e8f4c986011408090e019736100393d3061804540c8102b27b4ab79e556c542011313d1ed9a8402260640812a3da55d4727a60c3008a120c0239919aeaf1d229930c0229f1332a01224a22206750402324a1510e9808a830c8138c08526b2b5c640815849a55ba02448c0232ab71902042546956e130c09d2292ad9433a601220a2004c302327a4ab84804508cca3910a890e019736119333aa01220a23e666540244144012061526d5a5c0238c2a4dab4c4d00090c22a937284c202548a4ef]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g440 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 1, 0, 0, 0, 0, 0, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g441 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0xcea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g442 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g443 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g444 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (47, 0xc83db4641dce310f6d17853c0a164603a4ade1d25710e92b90b4a3d454b2102125b0142c8887495b83a4ae027256d0492d788496b84ae29c2281421092d7879c5383a4ada1a0b3c0c8ff0058029828006a0726bb090d448442e1c1c34fe0726ba039320034a3d814165407263e01811d0249ae40e4c7809263d04931f82498f00e4d7207263d03931f81408e4060470030239)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g445 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] 5 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0x3b0cea17853d8e02e486c1eda3500a6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g446 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (67, 0x1d04400e63fdc711d683788721147d108a3e8a6d300e352a9f98522f4d0a9245f2c772f963c998b0f44e4aec0925b20492d8995f2c0c502966148bc04932102499043ce3145f2c732f963a97cb1d8b440505a20272d10131688094b440485c20fe2d0fb69687db0b43ed6591a432b8fe30647eec323f7e191fbe2a906c0647ef0323f7a0a0f10268feb9347f6c9a3fb24d1fda2984c11347f549a3fb04e1b310c8fdd0282caca203264e1198268feb12c517490031a471f48228fa190c7d00823e983f018a1f80c40fc062c7e03123d0903)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g447 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] 3 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (4, 0x3d87a99e04bc88a3e7877911a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g448 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0x430b56a185ab93014367e1a464b0b4c2505a552401fc910003470d1ba3028fd1c346c8c0a3e4505249f869391225e67812f4430b5ca12448d0618ee801a41400d201f8690c28000e7c911a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g449 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (78, 0x1965ff6bc553365999bae5230990a8e0c12c7860963d304b1ed5c58e8ad48c15716392e5230d7515d4ba8aef63a0cdae52305888336c12c72614575304b1d14242f8a121795090bd28485d94242e8a121715091b82848db54246dca1236b5f8d232f1539972917ead48be5ca4602ea2bc572917ca121805090be94c23f56e119cb708cb5090aba8485514242baa1215a5a0b572cd66394a4af00d28da092c9e81c990c0e4b66b0814a5292bba9495e55c58ecae2c75571639ab522f00e4c820725b155b8c52a2052c0e4c840725b2533e5829495d8141e060a0f00510eb42847fb9423fb0a11fd54f80c9a747d153603169b0188)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g450 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] 6 62 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x728fdeb947ef1c641b04d21732690bc13485ec9a42e24d21762690ba13485e49a42f44d217c2690b913485dd4242e44d21702690ba93485fc9a42fa4d21802690bf2dc23314242aaa1215b2b90a206484e832427c19213d2a911f86484ec324278e015ba05078137c29789a42ac4d215c2690af13485609a42b253097d2690aa13485689a42ae4d215d6e0f1893485549a42b64d21532880e1b508085a8403cd4201f6a101036883f9a44048d22026691012b48809da440500a0f016c08722847f593603124d236c2691b79348da89a46d24d236b2691b69348db89a46e0a121755090b835c772ca611fca121532b91a80648d2432468e0a0eff2691b09348d8c9a46c453097e4f80e19440811a83ed2d41f676a0fb43507da9a43ed6d21f6c690fb6b4051759c031acd15ba),
      (16, 0x2a920b3ac78c5ca468cbf1a4e7488cc0648d0c3246881923450c91a339484f1ca4276e3223f71920b3948d15ca4688e70a49)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g451 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g452 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g453 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (14, 0x1ea5066f925727c92b8be495bdeeb230ef0b817a941a8282cb4124d76f20b87788d44bbc3db5d814f0ec0a7b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g454 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0x40cbc55f24af100598e7f1010bf87da5fa3482fa0c77)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g455 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (9, 0x10b21448591a843c28fdfa346f0c1698858fe34247d220c25e7040f53)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g456 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 4, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (48, 0x81978a2f154fa345054f925797c92bbc6496ce4102951d593d8c9321c58a369fc4040fe201f7f100f3f87da9fc3ed0fe1f677e8d204543c122a1e01150f038a8780c7c232222000f1a28337a9419475641e345064f925707c92b746496c1eeb2231d59088b147ac543c4634506b150b2d8d141a4542cb2324c7d1628f68a85953bc2b85ea50680a0b2c02811d3bc3b9e263fc1110035)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g457 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 4, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (80, 0x89909ec4c84fa2642751323478991a4c4c8d0e1e147cfd1a369f0b4ac4c7efa263f7f131fbb9e8fa04ec7d0e2a1e05150eff8a87884e0297a263f75150b2b8197834b154ca605e0cae2c7a57163c2b5230a5ca8e12c553395199bca8bfed4242f6a121785090b9a848da94246dea1236c92847ec9423fa58a9caad48bf962a7328485fe6e119b3708cb9b84674dc23316e119aa121599284bea8485794242b0a121565090ae2848d8a4a12fca123635091b0cd003fa660007302f157a94154b154fa605e28ae2c7957163bab522f65ca9252c553f951807494240c141e092908c89388802847f6a4a1304a11fdb508feca847f5e463e989b018a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g458 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g459 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 4, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x15c58f6a123695a0b56ad05ae68e587ae91b314e8fa22747cf0641702320ae104935d02499006234ff450b3ca285c950c286e8225e94112f2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g460 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g461 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g462 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g463 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g464 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 3, 1, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g465 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0xab86475307d16983e89592581ac92c055c334aae1991570cc7ab864655c322ea83309520a86a78562d307ca6983e4f501b2fa7855c5307d1e9600b1480904)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g466 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (27, 0x55c3356ae1995570c90ab864052023829011e35437d7ab8647d50662e90123d592136ac909ad947d72ca3eb3651f5bb28fad5947e0ac4143d5f1f8fb0928057c7e3a9e156f5d212da5802bd68001ab40015480933)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g467 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (39, 0x5c44adae225716e0c1db706185b8309ae225636e0c11b8895adb8300edc18356e0c2db705fd5b830a2dc184f7112b2b8895a5b82ff6dc18276e0c12b40d51d982a46cc15216c1ef8b60f7cda85abed42d616a16b1b50b595a85ad2d83df56a16b3a5800c5a06a96d0354f660a92b30549d982a52cc152b4b0017)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g468 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g469 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0xb88956db8307edc1863790c0bbc86065ec303adc184b7112b3bc8607db83042ee182f7208d7ba84725c8239aae19a7570cc9ab8646d5c31fee41191570cd4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g470 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g471 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 3, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (10, 0x312146d851f42c28fa0e18296b0a3e77830031c087985f829e03a4ad97d0a78)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g472 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 3, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (32, 0xc4851ae24288f3a4691890a34cd8d1a6605a672e3e8398169ac4851162428832e3e8594169aca0b4ce3028871814418c0a22c60511e3028c726118f8c0a35400d1a63028d30c14a990168bc18017e2800af14005f8e0f30c60512618238f18146d8a0031)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g473 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 3, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g474 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 3, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (9, 0x1890a31d08463e2428873e2d17971f3bba852a5d4296aea11c7890a24)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g475 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0] 6 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g476 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g477 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 3, 1, 0, 0, 0, 0, 0, 0] 5 22 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (10, 0x35a255dad12acd506106982a33501513a80a88d3054d69431e34a18e5a208dc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g478 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 1, 0, 0, 0, 0, 0, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g479 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 0, 0, 0, 0] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0011
