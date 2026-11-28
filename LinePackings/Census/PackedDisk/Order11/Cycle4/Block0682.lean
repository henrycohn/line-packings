module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0682

private def images : List Nat := [
  0x80048238d453262200cc929d48a66465411538c2408066126ea291030048255d2532223008e9219482c001208e3494c888c02326e552290288ca09077ca1122a809b102338460119072675588c0231d44c66b03984a08c99c162200cc429d49440811a04536b278880329106524f0308aa08c99ba003090e23173a4410732a23266b2d08a9022c408cea224a13e04019b2451427c080334c20110e82a92688c0239106526b008ce4309582a5361015544ce48c02440ca24dcca308aa026e408d0011945184f9220022a408b102338020110672a50688c02320e552691180463a8a9452064ea4309ea440503026da91c95828a23e71434e3038c2ab26882cabaa46e940ec201cc20289989513cd4ca08807a0d053880ab26682474510137c4cc48eaa2026f899891810233d5469633110064560c549e0119848d1c85484401952439948a80460a3471912008ce24d9042a86ac1b2008af429c0230d58284890a88548062b60e110065224e65220408d2229b0a3c0c229c2326b0900c24388c5c2933080483a8a449a2300904498eaad4c202b1999c918102548d0651e563880aaa668246063a8430a2a448023408e6490aa08067221261154acd23641c75101461013544ce48c0c2026a899c919a801126e429916028f988c98aca2800c4921cc550522014f419948d600111c64299300a50a910b6bce0800447190a64c0493ea241db058050754885cda7001cc988c98aca2a00c49b98a440d5008907214c9a8149448c43ce398eab825c5698005184e23110acc52301c8811955c81583c8a434e304c464308e82a82a900a7a0cc94440a4a26629e92801283c8a434e39d002238c85322021850ab9126ac483020d911d5580cc2504a4ce2f010c293a08a3562418106d48e9ad932281572046824755c9d02b4c02028a8b26879c6403151acd0f38c0430a0eaa24d5d2646022a7184800984a19ca8cd22400c4ac9cc544026129032a4e4808613a6c442ab6548e04d5030906700449d10a64654228116204674ab0719a82004a34002255c85326ca11409b90234255228116204671810748485d5a534802241c8532b2a21427c0803344a30208911d568810454ce549a5010c2831c895560208c8551d0934d01010d9115478086139944426b85402238c853274891409b10233a750088e3214c8901593d51434e32028a8cd8879c640514f9c50d38c40822ae32a4d28088149ea3428d,
  0x15610137c4cb48c801214663e3498048811c69299422a9204588119c81009033952ab4ca1026da91317994204db42262f3100254d88a3e26408126d48a8bcc81028d911517988012994449f1038c2ac6686acb3232808a9c6120c40095162254781c61566c44165040c2ab1c892ca0618558cd0e596001208e3494ca54d06c8022bd0aa80ce2205162a42200cca29d34c444019cc9aea9888803394c855331100662a6eaa62a81015638d248e8e2026a61a091cc8ca012e508d078914518136121265229010e35baa01208e3494c8c40461942ab912308044424aa3dae10088341549364034082525cca08c023a1564d2b99154031c811a13551828a08033e2a954440350673d440563333123028809be2662462200ce651699c62464c14538c24300471942ac112048c27c2a82b5753426e1012c22808119b492caf888803315472671110066514e4ce321228a3022c23844019ca641359a9c40566c3412330048241d4532623008e851899ac46011d2831355820eaac46495b21224fa00878a9824522a010f3639ec202b199969180468208a6be541424ba80c54b982019c48228c54a6c202af899691880461a089add563880ac6665a474610137c4cb48c0c2026f899691d08c9822a71848110066214e9d230019c440a6c55046011c8832755808aa31029b8d001194518517a24071013530d048c44019504329279840222ae54a0d]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27280 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27281 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 3, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] 9 511 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x21280d92d4dc884a03a1b80980618fe121f8b48c9f22464f9222a94c84946e87499564247d2061902909409482a5944152de0fa815109407082a5f00c31fb1fa2d184946b47a8f0c3d47871d213e0b4e8c04e8aee39615c0b261c0bde0f84e68c42745761cb0bc8e585b05ef09c1f47b41cb0b58bde1282c835c2f78441b9b68858c33068742c2745781997240c0b39c5ef07a2d3a2612219e8a8a8003a92961d494c0b261889d35442ca56224328412219e088a8244453fa1d494a14412f8a209804e9aa024433a1114ff07525244302ce2181bd0fa81705906a82c83561d49480dc04a86097b8304bda1630c80b18648546e1420734e1251b90814b503cc6c81863ee09226805950602ca7e81241d60513b8038def8144ee80a276e0513b40289da8144ed804b03401330e),
      (21, 0x3d4f911ea7c90f53e4c0a61900530c9029865014c3347a9f200530cb02986607d1ec082a59a4152e120a97c8fd16907a8f1027456f039da701ced3482a6064c4502)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27282 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 6, 4, 1, 0, 2, 0, 4, 2, 1] 8 62 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (37, 0x792cb63c9d179dc7ca0ee3e4a741b7a390a739c85390e2642871326e3899081c4c844e263886f17b63681909a830c8d211e66701903205c81902dd0c686760c32062fa4271852134be909e5f48502e11069708838b6475a591f992b8d411504c48a826624f2a0827950494c23cca203204f2a07)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27283 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 4, 1, 0, 2, 0, 4, 2, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27284 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 1, 0, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27285 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 0, 7, 4, 1, 0, 2, 0, 4, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (28, 0x4ea4e0a6a0f8531052c965d0d4a9c10229123914891e934123471fa02291261148936903c064531d2238bda914c7568a63ad46b06ba298ecd10d340865083420ac21f94211083a3e8315cd400eb61f94214f86afc7a035a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27286 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 7, 4, 1, 0, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x228dd35146eaa8a374b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27287 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 7, 4, 1, 0, 2, 0, 4, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x15302468a375e45223c1f941f142cd908a44904328449f942290831da8314c15131cca2912794c2b70a50ba04f89352899b5942cda89f1266)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27288 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 7, 4, 1, 0, 2, 0, 4, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (22, 0x168f672b47b2f5a3d9fad1ecd5148952ae517f5728bba2912b95ca3087c358c4531dd2cdf8b55cd878b0896c57361b2287681582014841494418c811f87c10f82f72aa0fde)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27289 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 7, 4, 1, 0, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27290 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 7, 4, 1, 0, 2, 0, 4, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x2edada1722714b60d6e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27291 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 4, 1, 0, 2, 0, 4, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27292 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 7, 4, 1, 0, 2, 0, 4, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27293 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 7, 4, 1, 0, 2, 0, 4, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x1782412aa09ce5507e42f0282154137ebc0f8a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27294 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 4, 7, 4, 1, 0, 2, 0, 4, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27295 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 4, 7, 4, 1, 0, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27296 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 7, 4, 1, 0, 2, 0, 4, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27297 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 0, 6, 7, 4, 1, 0, 2, 0, 4, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (78, 0x1dc34348a3752451ba9bb0b1f5146e948a3747451ba7a28dd21146ea0d22688451ba4a28dd45d64212eb210a7490222fc30b1ce44ecd82a2f6c1510b9173a5b05458d82a1e719befb8c668dc63322e00c9b6421a6b7ca4a514892293308b452249349028db84e4adc27276e1c8b348ce11b647a4d82a306c1511355262114c73e8a63a6691821b60a8b5b05456d5498768aeb0360a87d14c762d82a29443482b5d2499ae924ed549304434e2a298eb914c768d22d644434f42298ec1a2b3e0c8328967952fb30d77990650eca2a7c3e1abeb210d298c5942c402aa6201541e80d64f406b67a035c6101213045621822b16bf0f38)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27298 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 6, 7, 4, 1, 0, 2, 0, 4, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x4522411f942051488e88a447e452241a2912125a78c27e507a95a0cd22912051488ee8a4473948e0449c59524a3ddb2226fe91137ec59243a2c921516490c8b2485c5924362c921f1649108b2488c84f632284cc51426618a1331c509992284ccb16491a8f0e46c5924622c923312025d89012f448097e2c91c11c37f48d13464689a2e324ac314266e8b248bc5099b62404c0ff304588b0ba445859a18bc030e4299870e42349112d14890e8a4495859f5c348ce19fe670cfb63a97db1d0a298ea618bbfefb63b585aeffbed8ec9f6c75e8a63af4531daa1941d59e54b8cc35df849901328a940f86b0a86508b8318ce41013b0f406ba7a035e608ac54084445ee576ccf3a058015d8bfcc111f6c750fb63a77e2c803ed8e81eab486f80b9d7b9464bd46b39e605aaf10fba),
      (52, 0xa22475d0d868286c31b4171619ab9474fa299960e4a93c4a429da82dce1050618b90b0c64a69b20cc3eda0ea6adba732541698284d228dd89146ec68a375c451baea28dd65146ebe8a375a451bb0228dd91146eb68a3761451bb2a28dd99146ece8a3756451baba28dd625e75c47e507845223ca2911ecfca0f27e507645223fa2912011488ea8a44763f283e9f941fcfca0fc8a447145223e1f942011488e48a447d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27299 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 6, 7, 4, 1, 0, 2, 0, 4, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x86324a431924ac109d2ae6c39afbdad2b9b0eabef6248a63bd862e32431718abb02d28a63bf452c37529913d14b0db5b2b5676192fbb0c8a914c772ec325976191bd6565ad5cd8774e4e37a72719d39387d66fc94ae6c3d4531dbd58c962a86caaae6c3e4531dc2298eedd86494ec324976191c3b0c8da82e20cae6c35a72714d3938a29b1a40ae6c37a93a662b9b0e2a2c46f4e4e16a7270ad36347d14c7794a644e4531df228648d14323e8a1921450c922286479143b308a1d94450ecaa287666902bbb4815d8a40aebab04009582006ac0ff2450ecfab0401958200a8a1da3560803a2864711432348a191b450c8ed205772902bb6ac09cd5604e62a827228c004c8a1d9c450ecea287689581ffcac0ffd5607ffab040015820027c17af3e0bdc1f05edcf402334600a7),
      (95, 0x52992fe18cc52b47b3aa0b885ad1eced68f6795274cdb72cebad1ecc2b2b2feb47b315a3d995512376e2a7c4b47b41a5325dc3171adfe5ab96e58bc86324d2d1ed0968f666b47b3d5a3d9a2d1ecfabef6270c64935a3d9bad1ece2d0a7870c5c63b61eea5a92325fe5b10ec32295a3da0539387ad0ec4b665f6a7619243b0c8d682e2134e4e275a3d9b549d32e9c9c296853bdb31f88228e38514894e8a44a85728beab945f95ca3008a44a45728c0a2912955ca3048a44a6b22a1cab945d55ca2ecae51785728bcab945e914893e8a44a04522514c14d62c8a8748a44a35728bdab945f11489428a38e276191422912b5d86468ae5183a7271922912a95ca30a8a44abab2178ab946191489588a44afa8a17ed894110f86b147c358b3e1ac69f0d638f86b1f5b2bb7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27300 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 6, 7, 4, 1, 0, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27301 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 6, 7, 4, 1, 0, 2, 0, 4, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (58, 0x2e2a7c98856c3c52b53e215b6d72272ab913965c89cbae44e6218c92abb6b695db5b62e44e21722724b91393c12550c31719572270d874076c21281bb0c92dd86472bb6b67a727152edadad76d6d4b913875c89c5ae44e35722718b9138e5c89c7e0929fb0494ff813e41bf065edf832fafc197f7e0cc0bb09bd2d835c96c1ae9740b60b997995f5856af6516f781034ba05b1dd02926ec26f0b60d6b5b06b62d835bd6c1ae0b60d71ba05af5d02d7ee816c5732f33)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27302 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 7, 4, 1, 0, 2, 0, 4, 2, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27303 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 7, 4, 1, 0, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27304 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 7, 7, 4, 1, 0, 2, 0, 4, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (82, 0x2282e9114174c8a0ba6c505d26282e9514174b8a0baac505d5a282ea51417538a0baa4505d5e282eb11417598a0ba8c505d3a282ea114174f5604e9ab027515813a0ac09d15604e92b027595813aeac09d85607e72b03f3d581f96ac0fcc5607e6ab03f59581faeac0fd85607ecab03f41581fb6ac0fe65607f2ab03fbd581388ac09c55604e0ab02709581386ac09c95604e52b0272cf82f647c17b35607ed2b03f8d581fc8ac0fe05607f0ab03f8a284cb514265e8a132fc50996e284cb914265d8a1337c5099ce284ce91426708a1338c5099ca284ceb1426768a133bc5099a6284ccd1426688a1333e44a09cf86b07933163c89418e38a8cf184afb8c257e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27305 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 7, 7, 4, 1, 0, 2, 0, 4, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27306 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 7, 4, 1, 0, 2, 0, 4, 2, 1] 7 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x3282eb4ac09c73e0bdaab03fa7284cf18c2627)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27307 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 4, 1, 0, 2, 0, 4, 2, 1] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27308 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 2, 0, 4, 2, 1] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27309 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 4, 2, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27310 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27311 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 0, 2, 2, 0, 4, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27312 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 2, 2, 0, 4, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27313 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 2, 0, 4, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27314 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27315 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27316 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 4, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27317 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 2, 2, 0, 4, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27318 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 2, 0, 4, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27319 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0682
