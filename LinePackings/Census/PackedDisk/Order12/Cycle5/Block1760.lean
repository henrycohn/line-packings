module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1760

private def images : List Nat := [
  0xbc848a180f8a88cac048918177a88c719020560c22a578d8cca080f928881cea965dca200d0059446523348cef80ab2436e0229e75ccceb0811a3088aacce98811b3088a8af253e202312782ccea8813b30886188015952451f169902052ce22a7172cd0a804dbc9049190205e8c22a2f91902052cc22a2fb990204a8c22a2f9accea804dbc104128c0241d662675330402411453e57aa593880877d94214006728959a5960384684915595b7a826c22622559e70584674113595b598ad0436a0229e798ab0436e0229e71dd3574d903008a0508a8d98f38d33618801595044a8f6990204a8e22ad18190204a8c22acfb99020424c22a8fbc0489180fa288c33040249165468f809c6056ca232694194205e4e232918190205e4c22a8f65804518517d1126d048b18119a88e65004518577c9106c848a18178a88e718801315044a966c848a1811b288e43c4aa18179b0903200253892a45964194204a8e2323793448a18178a88e90a06036aa23937934d0a88174b88a14006728969a5948344891817a288e809c605a6a23135338402215664692128c0255d262637340024309693d546440451857a490e434d0a8813b388a6188015150449f76990204a8e22a377188013152452360588a9b99138d356188014d50451f7919020368e22a3764cceb004bac1048190205a4c229f58190204a8c229f77300451856a4910a99020424c229f764c04518577d1100394465a7548cf173004518568d1128ccccb004bab9044484aa18178b08e858ce988154b08a819020364e22a9795c48a180f8a88c95048b180f8a88c85848918157a88c84848a18177a88cabe57889474b08040a06036aa23ad3618801454e44a97128c0241d462676409c604eca2329184848a180fb288c9b616a89077a880330402411453e56409c6042ca232937190205a0c22a5575848818159288c440ceb0813a308a7404891817a288c719020424c22a978dccca080f92888a44ccb004b9b9047020612ea444aed809c602ea8232d3601c614ec4442ab7098604ec822a917098605a8822a51581c614ec4442ad758cca08119288883655b89077a880589c604ec8232919b615b89077a880981c612ea4442ed8818614ec443aaba89c602e68232d18898605a8822a4f98986046c822a8f8898605e8822a4fa0186146c443a6b04d4465a3548cef658045184fa491075448818179288c44cceb0811a308a74cccb0811a28889c4ccb080fa2888330402491153e97348024308fa4556854ceb08099b08a340024309793d5445c4a91811a308e048c243a1769575040c2459d56957385c489180fa288c3480243097a3d51,
  0x138c025eb164d2b138c0256766452b3204025e54545ed8808aa184dbc90e3204024a96545ed599d598811b308868912b9811a288e9808aa184fbb5100204685257595af30048b308f8cd5530048a308fbc5530184893a1769575018486c24f2aef5532d1980834d5c6bbd4204eb023127019d3a89056de0a01193889477de88bd1420466e23127a59420466e2312700954b9911795b20204674a15595b730048a308f8cd56300489308fbc5543080462153b45f43004883095bbd5211804641d79a575aaa57780834c586999d55804dbc1041d53365dca200d00288c9da3548cefb19cb98811a3088018486c24f2aeb6011d69a9833c6881008cac0d34add6011569b99138d3592a97780834c58602a55780834c5868090da98179288e019d6991834c68a019d6989056d60a01194889477de486d5e814ec401a0b7008a91857ab51041a0da8813b388a819cba8813b3088a99cb98811b3088732d3480878d1423004aa38919a59692040355b682caf9090db9811a288e91a0db8809ab88a4094fb9813a3090100ceb28899c59412a57780898d186019cb98811a30880090da98119288e100ceb28938a5947deb251e20231237008aa1851bb5127c6f451e60231230008a9184fab510130c024ed453e29b19938880fa28881008cac0d34add76d102046ee22a67aa880146d2435e7b288014692435e702a8f880834cd86100cca2091bbd52ac90203eec22a2700910a980f9288cb2a55780834c58670910a98179288ca008a9184dbc10e310024315793e91baa8f880834cd8662880146d2451e7a2acf880834cd8601848859d5695736008a91855b410e7199598811b2888a99938880fb28883004893095bbd516008aa184fbc910acece60d2022a27320402561253eed7aa97880834cd86999968880fa2888320402425453eeda8910b980f9288c80912b980fa288c90910a90175b8cc50910b10159b8cc7d144046e2332697c944056c61220d9514403ee2332298d14403ee61224d5008cb2053ab8d011006749568a59495608136e03396565144046e61224fbaa55780876c10250910b1013a38cc78912b900bac0cc5008ca2053b38d09c6f460d20229e750910a9013b38cc90910b900bab8cc9510203eec22a27b8910a900b9b8cc3204025e1453e4d5ccceb004dac104]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70400 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70401 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70402 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 6, 6, 5, 2, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (20, 0xe23fa0d25c9079bf30c921f0b45990a082b090609082ded079c0201994c019590064bda04e32e0593aa01994a04e2bf032289021ed901953700adcf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70403 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 4, 0, 6, 6, 5, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x3198e33099a436e2ea2ed353309b4a343bd52cc7cb2ed36d343bd02cc7ca354812343bce339b92329e043193703097242813882fc6532d92932813892ed36a2d92922cc7c42bc59822127e01956e2a97e82986881686931686922818f927c5e72612182592182392832445e72445e92394e62212831906a21906af1906a82105922085961f0e881d08bf1d08b71d08be1f0eee1d08c11e8f291d08c21c88311c881a1c88281c88211686a51b86a21b86a81b86af1906ac1a0d8b1a0d8a1906a3188bd2178e13178e14178dfd178dd4178dd8178da71686a9150e27150e1f150e021405e71405e31405e2140647140648140646140645138d970f05ba0f05b91085b71285bc1285bb11864b11864c11864a1186491186101186061085920f0596),
      (96, 0x55a5b155a5af0d25d254bb8b2214d13785e73785e31f0eef1d08cc1c88073785e22818ea52e2ee4199c83a19c850bf964a62ee53f08743b567403f962cc76e4e578d403f893a282e50bc6328138252e7334199cc4898ed5162ea3e18e347128d4cbbd54653514653533d1b4a3d19a43f88bf3f88be3f88b72085ba2085b94d476e50bf894fd78d4e578a4d22494d47ca4cbbce4bc8123f88c14893823a19cc4a67332ca249499ecf079bbf47129b4653703f89102085c248938947129246536a3f88c245a4b3443ade3f891a45a4b2443adc3f88cc41a68941a68a43c34042bf2f41a82e403c633e13643d17163f89073e13703d17243c25b03c25af3b13af3a268a3a2689393f2f3843403786483786473786453786462818ed2ed3512d928d),
      (4, 0x59354658bee05724b256badc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70404 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 4, 0, 6, 6, 5, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x711b92701e043c25b33c25b16f1bfa6e8e1f6e8e276e8e026dc7ea064e57601a3101958d2a97e06c13a86b47375a19490a08310a08280a081a0906100906066a47ea2a9a315cce57064e5669a2a84d47c423927e0b45980a0821079bf20c92200b459a0a082c09060a082dce079c0101994b01958f064bd904e32d0593a801994968c7370322a8679ede6606886506926506936506a562a5dd613b920a080c62a5c862a5de613b8e613b9562a5d1613b8764abc163a2a162a5d2613b8b0a08075a15286017c80a08155a15365a15386017c26017c15a158d6017e05a156e6017e82394dd2a9cc82a9cc72394d12394d55f16210195380195362a97c12a97c25e96215d1c0100adce5ccbd95b632d5a194b5a158f09064c09064b09064909064a),
      (42, 0xd25d154bb87601cc7780dd4780dd87b2bc1780da77a22a16506a90d25de0d25c854bb9554bb8e601cc8780e13790bd2780dfd780e14728e88770d974d47cb4cbbd046536d728eee079bc047129d465371750f2c770d92489388471293764653750f2974b549733ee9728ef274b546733ee0728eef711b83701dea728ef1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70405 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 4, 0, 6, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70406 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 6, 6, 5, 2, 0, 0, 4, 1] 5 22 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (45, 0x59354958bee95724b356bade55a5b355a5b00d25dd54bb922214dd808d8b808d8a339b83329dea3193643097167f9bfa7e93af5d1bc02ed3712d929d5d1bbf2ed3702d929b0195282a97c82214d55d1bf22bc59a7d12202105b77c05bc1f0ef21d091a1c880c1b86a31f0ef11d09071e8f2c1d09101c88151c882c7c05bb138d920f05c211860a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70407 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 6, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70408 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 6, 5, 2, 0, 0, 4, 1] 8 190 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70409 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 5, 2, 0, 0, 4, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70410 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 6, 5, 2, 0, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70411 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 6, 5, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70412 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 5, 2, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70413 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 6, 5, 2, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (19, 0x881b2f881b338513048413608416cb84149a87a73c84170e87a6e48692168415ea8414978415e98512e0841496831b7f831b8c8213418113a6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70414 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 6, 5, 2, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x8ea8249413c584165f87a6e384166c8416638414c28416628512e18414c187a72187a6c78416678416589313008414be8ea76e8ea7d88416579207cb91920e8414bd8f99388f954e9005db8416548f95188eaa258c93c58d1ef18c93c88ba2ef8a0747891303)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70415 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70416 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 6, 5, 2, 0, 0, 4, 1] 5 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70417 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 5, 7, 6, 5, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70418 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 5, 7, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70419 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 7, 6, 5, 2, 0, 0, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70420 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 5, 7, 6, 5, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70421 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 3, 0, 5, 7, 6, 5, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70422 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 5, 7, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70423 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 5, 7, 6, 5, 2, 0, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70424 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 5, 7, 6, 5, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70425 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 5, 7, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70426 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 7, 6, 5, 2, 0, 0, 4, 1] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70427 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 7, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70428 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 5, 7, 6, 5, 2, 0, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70429 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 7, 6, 5, 2, 0, 0, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70430 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 7, 6, 5, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70431 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 3, 0, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (52, 0xa8923aa79221980608980618980612a6122c9592a29599489595899806139592a1a595dd959587a4997c95955b9f0b429e065ea3b63295955ea3b613a3b60895955ca29a07a29a7ca29a7aa113d3831b78a0120f831b779f0b459e065d831b82831b7e9c193995955d831b80831b7c9d93699c1932831b8a831b8d9b993d9a119999997799997698064d96922c9806409691f497139f9691b99591e2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70432 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (66, 0xb28b4fb28b569f0b36b10637af3eb29592c1af3eb1af3eafa29a089f0b33aeb67daeb67ab0b0679f0b2e9f0b299e063caf3ebeaeb67f9592d4af3ebdaeb67caf3ebaaeb67ba29a0aa29a09adb517ac813c831876a791ec8318759f0b3983187d83187a83187883187c831879aa183baa183aaa183d831881aa1842a791f8831880a791c0aa18419f0b319f0b2c9e063b831886aa1848831884aa18478318829592d3831885831883aa1845aa1844aa1846ab087383188daa184083188b83188caa183fa980c3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70433 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 3, 0, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (71, 0xc30fead10db8c14983bebc27bd5b22d055cecc9262c30fe7c14980cf5abbceb041c30fe2c30fddc20dbdc14982c1497fbebc3ebd5b20bd5b1eb4581ccdd614cc9264cc9263c8f5c6cb80cfcabba2c30e2abb4d03cabba0c45391c30fedbb3109bb4e66b53f59bd5b21bcf1bbc975afc8c607c7467dc0e471c6f5d5c53ba6c45377c52456c452d4c30fe5c30fe0c20dbcc14981c1497ac0e474bff6c9b53f60bebc3dbd5b1fbcf159b53507bd5b1dbcf0f3ab0c09bb50b1baf5d2b9009eb8832aab085eb7457cb64878b53f5cb450f0b450efb301f6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70434 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 3, 0, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (54, 0xa8923ca011f1c20dd9c20ddcc20ddaa611f49c3bbb9c18b29c2496c20ddb9c3bb99c18afdb94d6c30fefc20dc4c20dcadab4619c3bb79c2492bd5b24c20dcb9c3bb5b4581b9c248bcc9261cc92b0cc92aecc9252d99842a011e9c45375c30ff2c20dc3c20dc9d9a182d998479c3bb39c18a69c2487bd5b23d86f4bd791979c18a0b450eed6aca186921ad59244d59243d48e2dd48e2c9c3badd337a09c2473d21cb5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70435 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70436 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xe79cccc3108bc20e0ce6b46e9c24aabd5b4cbd5cd79c24a2a29a13a29a7da29a7ba1169be59881a011f6c4537ac3108ec20e0be5a1cbe598849c18c39c249dbd5b4bdd647c9d91cf9c18bddd647de431969b993ea49988a499879c247fd21cc4c31086d10e03e2e657bebc32bd5b4ae35607a29a14c31083e2e621bd5b48b0b04ac3107ec31079c20e07e2e648e2e629bebc4fbd5b47bd5b45bd5cd6cdd615a29a16a29a15e17214ac813dbb4d04cabba4c45395c31089bb310abb4e67bebf62bd5b49dd6476de646fe0c60cdf472fdd6477de6471cabba8c4537cc5245fc452e2c31081c3107cc20e06dd647ade6472dd6479de6474b53f6cbebc4ebd5b46dd6478b53510bd5b44de6473ab0864b7457ede6470b53f67dd647bdc5e6bb301fb),
      (1, 0xa49983)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70437 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (46, 0xd5923dea0de1e9bbb5e82665d5923fd59241d59240ea0df1e9bbddea0df3ec12a1ea0df2ea0df0e9bbb9e9bbad9c25a3e82672e9bac7d59242ea0defefb7a0eea7f8a499869c2592a49985831b8eed184d99997e99997dea0e28ec12a2ea0e24e9bbbbeb1be4e82673e9baca999981e9bac4999984999982ea0e19ea0e20e9bbb7e9bbb3e82667e82666)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70438 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70439 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 6, 7, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1760
