module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0421

private def images : List Nat := [
  0x331020129153ef2331020125153eb6a8a6e302ca23131a02ce30a70434ab6dc4895011511c68dc045504d921c68d8045504d921c6102f251234624ef85802448877aa8c33102012d3545f46ccd0ad809711423310201293545f741a4a1028e23237882ae30af2434ab882ce30ab2434ab68ab0302ca23933702d030ab2434ab9094401ad56452f5098401ad574d31b54488480f51186331020124f552f084cceb50096114265040229077cad084802450877aacc44802550878b2ce331020120f54ab6120803398b9da3403902342456de8a13880331498d2f2340024488fa2acc048c2441c55d6cc9020811ab672cad9094401a966452f121860128f54a3685c489500f511868580674c834b28a102b0412f253ced102d0412b253ced054488480f5118600a6e3028a2313104002448877aa8c120c022991a5a6e120c02298f9523601186122d574d711218601290549f73310201291559f29c4ceb5009611423310201251551f780aae302ca2313340ab0302cc239730094401a936452f1224a2028e332371218401a8b75a71122ce3028a23233b4c488500b719841228c202d033973012d040aac33a6ba4c488580b719846194400a9044aef129c6012c96527091a88102cc22a2f91a8a102ce23131129c6012d164d35254024498b819d6a8ace3026a23229882f4511e2449a7482f361222551e74827561222559e7982f1611267556368a97921e022a27a8a56821a0229e7882cc30a6443aab582d030aa4449ed58ace3028823233982ce30aa4441ab98acc30288229f1b0a8c30248229f170acc3028822a337d4489580b819846194400a90449f63488012191a2ace340801218f92a9634802451d151196154c02390bbc1b298ace3028a23131130c023a49bc174954488580b71984a9208102cc3397304c488500b7198480ace3028a23133550046585371a0855c046505371a08b0a8e3024a2313105c46650937220a33040229d49221633102011d2542b61208033950b32746194400a90449f781a481028c229f71508033117929f01388033116a2a323414400a8d449f6bcc046504b71a08a4c046584b71a0805206122ef934ab9d4046584b71a08012d030aaa449ed8d4046584b71a483504022a0f921b799acc20288129f1154c023209bb972054467588d8224a14c06859497119498ace202a8341ab04c046504b71a08acc488580b719840128e30aca441b38aacc2026233aa9a28046585371a08b026a2322eaa46761880122d2a29f1a344895c0b819c43304022a0fa225754c046585571a08a1d968cd4971002128c023209abaf291902012ec5522f8b2ca202861224f,
  0x1200675c959b22a6d2c81022e22a679d944009f0451a76554400a32459e7a4ac8101ec22a27bd648101ec22a272014c9c6c33be8812004658d3ab9700284895cc56c2ae1480675c89ab22a008ceacd854c6cabcd44009f0451a70384695d056d22abb6881022e22a670504885cc55ba6c0388cacd433c6c8ab14400a32459e7a36c81022e22a67b4d44009f0451a79d544009f0459a7036881022e22a6704d44009f0451a70314400a32451e7010467590bac1b2b5648101ec22a2795e88101ec22a270104885ccbaba6cbca88101ec22a270088895d477d22c04a88101ec22a2700048854c55ba6c00248101ec22a271218401acb74e34b44045504d921c6012ce30ab04357348ed48cd8b718041214401ad3645f41214401a93645f7011c811ad164d751214401a51651f7011c811ad464573012d040a8c33973012b040acc33973658045504f922063394201289646f2320801298fa4676129c601271626b600ab0321b779573]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16840 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16841 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (60, 0x4a80904a88e04a80d04cbe204aa3f0528c004cb2b03d8d502ac2e04a81d0a30ce09a4970a30dc04a8370a31b6063c7e04aa6104a88c04aa1b04a81e04a80c0a31db0a31b809a4ae00b3eb00b3e900b3ec00b3ef00b3b904aa3d0528a00829f10829f30829f407af0b00b3fb063c7804a80a04a80b04aa6204a89004a89104aa1c04a80f04a810063c7904cbe3009e4104aa40009e3f0528ac009e3b04cb2c009e3a03def5009e3c02aafc009e3d011c6d009e51)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16842 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 7, 6, 4, 1, 0, 1, 0] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16843 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16844 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 0, 7, 6, 4, 1, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0xc12f90c12f80c12f70c12ee0c12ed0c12f10c12f00c12ef0c13010b070d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16845 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 0, 7, 6, 4, 1, 0, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (31, 0x16a7dc16a7da16a7d616a7d516a7701aa50c18a73818a73719a71d18a72718a73914b738172f0016aa6216aa61150e9f14b73d04a87f063cfa04cb4904a90104cbde04aa3913250304cb2912e86f11b2ea10891d0f532f0e67de0d823d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16846 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (44, 0x2f9ca524a7422e949d2913f024c9562913e51d146f1d146e1d14721d14711d14731d147024caab2bc53c24a70825a7091324fb2dbb0424c94e2bc53a2ce8a82bc53b11b2eb2ac3fd29167e0c12e60c12e40c12e51088b30f533128f59e2700d226c73f25a70224caa423c5332285bd2112562012021f46001e990e1d19151c07151b0c3d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16847 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x30a50c2913f130a50424a71d25a7272913e62913e724a6c425a6c929167d29139c29139d2913a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16848 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x311ad2311ab2311ab1311ad9311ad8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16849 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 7, 5, 0, 7, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16850 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 5, 0, 7, 6, 4, 1, 0, 1, 0] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (20, 0x311acf0c12fb0c12fa0c12f20c12f40c12f33805e90c1302370e9f368e3d3509093509963488553488543488513488503488523488533386bb328c08)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16851 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 7, 5, 0, 7, 6, 4, 1, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (82, 0x18a73218a73118a73314b736172eff45a4d916aa6016aa5f14b74014b73c14b73704a88f04a88204a87a063d0304a80204a80104a80e2f9ca304aa742e949e449f9004cb4a04a904431c93431c92431c98431c97431c99431c9604cbe104cbdd04aa3c04aa381324fc2dbb0504cb2a04cb282ce8a942631111b2ec2ac3fe41b17718a73518a73618a73410891c0f53324076180d823c04cbca04cbc91c07161b0c3c04a87804a8003fcbdb04aa362dbb153fcad33fcad42ac3fc3fcbc81b0c3a14b73b04a880063cff3e89953dca8604a90204cbdf04aa3a1325023dc9a73ccbab11b2e910891b0f53303b65b70d823b3a0c0a3906ca)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16852 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 5, 0, 7, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16853 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 5, 0, 7, 6, 4, 1, 0, 1, 0] 6 46 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x16a7db16a7d916a7d416a7d316a76f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16854 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 0, 7, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16855 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 5, 0, 7, 6, 4, 1, 0, 1, 0] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0x4b1eb21aa25c19a71c4aa72618a7241aa25b19a71b18a72318a7254912de0c12e70c12e24912dc0c12e348271e4794794612dd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16856 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 7, 6, 4, 1, 0, 1, 0] 9 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16857 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 6, 4, 1, 0, 1, 0] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16858 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16859 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16860 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16861 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16862 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x4c0669)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16863 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16864 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16865 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16866 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 3, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (77, 0x30965b5d94e65d94e55d94e46c92186c92175d92835d92825d92816a45e76a45e86a45e96a45ea1d25406b12836a46553096403096531e95d56918f96899e044c5e767e4b81d25416612186545d51e95211e95995d991a5d94e7648f296308c26296365d99192b9ec46115872b9ec5608daf5f05ea5f05e95f05eb5e86a85e86af5e86a25d927e5d927f5d927d5d927c5145984fa50e5145971d253a5c47c44fa50d5c47c51d253b5b06925b06935a06885980ce5881775780eb568c4d5587581e95b24f9fc15405965385925217e84fa4d251452d30965050156e4fa4d14ee8441e956c4d0049)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16867 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 3, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (23, 0x721f525d94fb721f50721f53711f2e711f2f711f2d721f51711f2c608db26d0dae608db16d0da85f05e45d928770c1b36f41ae1ea0236d0dfe6e065030a0501ea00a6d0dfb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16868 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x1e95127bbbce7bbbcd1d255181c81275536b1d25475c47ca5c47cc1d25487a12927912a975536a80528f7793896897357f17247552903096437e13707366e11e953c26a21e7912a726a1f74fa25f4fa2604fa2666899c66f22446f224526a1f64fa25e6f22474fa23d4fa23c721f5c721f59721f5a721f5d711f33711f35721f57721f58711f32721f5b711f342b9ece2b9ebd7d9ed67d9ed77c1ecc7c1ecd6d0dde6d0dcd608ddf7bbbda70c1b46f41b130a04b1e9fff6d0e107bbbd026a4ba7bbbcf1d2552269fbb75536d4fa51275536e1d25494f9fdd5c47cb4fa5115c47cd1d254a4f9fdc7a12937912aa7912ab7846534fa51075536c779388689733689734761e044fa4e47552953096484f9fcc741b924fa4e37367f01e95464f9fcb),
      (26, 0x7f1b4a8425f93095f37a128d7912a87bbbd57bbbd47912a41d255c7553517553527553537553541d226a1d25577f19a47551f830963a7798ed6899c78362ea67e2e6689b641d25587e18e382e4cb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16869 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16870 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] 6 43 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (29, 0x8f0dad8f0db58f0db68e12a68d1ef18c93c88b06228a05e18985de8985e08985e18805a18785938805948785a14c07244c071e4c071f86867f85869085868f86870e8587198587184c074e4c074f85873d8586c54c0744)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16871 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16872 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16873 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16874 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16875 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16876 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16877 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16878 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xab1a839419b3aa18f29419bb9619bfa92ac49e40509d99dd9e404e9e404f9d99d69e40539d99de9e40519e404c9e404d9e40529d99bb9d99c49e404a9e404b9d99baa23f8da23f8aa23f899e3fe3a23f8ca23f88a23f839fbff49fbff99fbffba88f8fa23f8fa73d159e3fe4a6379ea23f8e9b03449b03459b03439b03429d99e4a499cca509539a8140a23f99a23f979d99d99d99e3a23f96a499c89e40479e3fe5a23f98a23f959d99d79d99e19e40459e40469d99bca3b977a23f949d99e2a1175c9fbff8a038b49fbffa9fbffc9c9a869c9a8a9c9a8b9c9a829e40499e40489d99c09c9a809b03469a813f9983459888b79619a39619a59718e49619a49718e39619a19619a29718e29619a09509d894199f93899a92013e9100e790000f),
      (93, 0xaf23c29e4060acc049acc05facc05c9e405dacc048acc05b9e405e9619c69619c29619c09619c39619c19d99dc9d99db9d99bfaa18ee9e40629d99dfacc0529e40619d99c59e405f9d99c3acc0509619c79718ed9619c49619c59718eaae40579fc04a9fc055ae40549fc04b9e3fe6a23fa3a3b971a1175e9fbff5a038baa73cfb9e3fe7a6379ba23fa4998346998342ab1a849419b4ab1a80ab1a819419b29419ba9419adab1a7fab1a7e9419aa92013fae4058ad99d19fc04cae4056ad99a0ad99b3ae4055ad99b29fc04d9e405a9e3fe8a23fa99d99d8acc0469e40599d99bda3b975a1175f9fbff6a038b89c9a879c9a839e405c9e405b9d99c19c9a819983439619beab1a859419b5aa18f39619bcab1a829619bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16879 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0421
