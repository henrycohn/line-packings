module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0496

private def images : List Nat := [
  0x1008c71a295ce0a93c041a58602a0f010696180674c482b60a01191128ef921c682c026c904999cb009b0410c0129847c53301971101ec220c0129849bd316ce0a3bc0448d80228c27c9106be4a3c40448c00228c26c10e99971101ec2204023a069a56d9996d009f04114c8cc041a5c66a8408cdc449c0a7c4041a586719731022c222066cc404b88a419b31022e229c0228c29410d699731022e22040339845cd31530408cdc449de66cc404c08a7008a30a3243440331449c52f689123022a23a4a101f16112730804821ea934460126c7a62b929f1010696198400a2a921e76a0408c9c451c40232069a5cb99991101ea22046011cc8a66b308047224a835ea944041a586010027aa0869e46644407a8886008a30a70438c0121847c951118048392c9ad02548c08b08e709103024a2310674c408b08a719931022a22040339444cd9180912301ea2320674c404b08a428408c9c461e08101f261147008ce221b382840339444c5929ba086194201006644407a88800910301ea230440190a8b24f100cc411f254040331048c94f118047324a8a408101f061147118048b24a7a44401a0873152310029320853cc4009cc82152310028b1c85484e3017041193989102016e3312c9c4043bd42730804ccc254586740809204a8090e2026b330c2012706290f73269010f1508061224e69571100ce92a29231c400a324298763a690106b81846012504b1cb9ba065b0402240e230465ce0811006921cc544c01224e8288c93a065b0402244601270531c9009102016e33220231029b8cb8a8807c8c2435e2448805c0cc50912201b033a6c4c4043bd42530808c846725934c4043bd420094d819e54480a934c2795107a8808c84662540239029c0cd638804cc4682e2c20133119cb71a12201a812a42440805b8cc008ce512704358a202323090f928807c0c24340a201f03090d11006929cc4c59071972009058aa4f010ed40a0e409b3019659b9865c0024154023102938d0789102026b3314244080938cc62a51010ef4095093c043b50282a4f120ec2024a83c043b5028326b3386920140231029b8d0509102026e330c20126e62910118048394964df0409b301965,
  0x7aa13010ed408c8101d061152899920096e4104c3026f511313100292a086bda254cc08a48e32840945844bd6674c026c104134c08cd44724c8102126114f31002929c88344401a2c72e69110068a9cc9a44c202337196989973101ec22226648407a8889008a309b04384401a4c8ad2f8808a309b2438440194c9b931308049222a7b668101f06114769a131012e228c201208929ed599d31022c220460120e9312b300486127053c06121d069573]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19840 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 4, 0, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (26, 0xc539018a6c090604120c041287002984304a1701004a41e26803c4cb06023c041ff014c0982981405310a03199412855018a65009a2e062990083fd8048ee0091de0123c4063300048f0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19841 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 0, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (30, 0x126d0864d7b110cbe221980126d7878194100ccc0622f424167024dc0049b661e065c126c8824da40311780123d40247b024d9d0e90ca06230424166824dbc049b561a1818326c0064d7d0b11de1623b8284630508c7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19842 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 0, 7, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (56, 0x3116a4431808499c1093352218e43e105c0c45b910c5f21267c424cc03a1db0188b1249dc4493b846c0bd8188b323979e4431cc0c5078bdd0816146042532c650b11094c41e395435851065100901c1000882a3e10445ee838f1c761d315a38610c6c0bd0189f519440c3075dc6b0a38ca205183af43075d85ee7b0bdcf516143e062860529e20a53c314a8a82b054852a2809c96614a8ac2951784e4b10971ba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19843 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 4, 0, 7, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (39, 0x2f742c5856619127f04b8f6628f68c038c8bdd041614625e7c306b0a296ed9a17ba042f740cbb49e0e98af28a5b20971c4b76808bdcfa161540062a380c54016479204a19606286c5ee769094d527b17c094308aec4d95583829072a2b054ca29a413d8c327b1664f62d09a2b412b1c7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19844 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 4, 0, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (19, 0x936b44433d110c8722193206230088643024db9049b524431888863a0188b92218c2424cfc849988188b4249dca4432748864f110c9b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19845 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 0, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19846 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 0, 7, 6, 3, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (51, 0x4432889ec5d110ca1049b2a1623d8126c60588f02219406435ec12e391b1f8017b9f62c2a8cc86c0025cb61955ea2f7e001284e8f8d7e1f1afa3e36007c6bd998865322114097300d75ce0f90861f21083e42289a7ea134fcb149f96293f3c527ea0a4fd20b11e2642f9812e5f1aea013217c41970fc7ce2b935ba234b1f009429ccc4308a4b6b04b8fe292db0525b70a4b6d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19847 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 7, 6, 3, 0, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19848 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19849 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 7, 6, 3, 0, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0x3714e6772fb0ea6bf1cc7fb0a118a752f88ea8431cc9ce39939a732740e22a19b8a72)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19850 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 7, 6, 3, 0, 4, 1] 6 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x1e00d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19851 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 7, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19852 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 7, 6, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19853 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 3, 7, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19854 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 7, 6, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19855 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 7, 6, 3, 0, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19856 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 7, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19857 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 7, 6, 3, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19858 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 3, 7, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19859 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 3, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19860 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 7, 6, 3, 0, 4, 1] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19861 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 7, 6, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19862 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 7, 6, 3, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19863 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 7, 6, 3, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19864 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 5, 7, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19865 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 5, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19866 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 7, 6, 3, 0, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19867 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 5, 7, 6, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19868 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19869 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 7, 6, 3, 0, 4, 1] 5 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19870 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 7, 6, 3, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19871 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 0, 6, 7, 6, 3, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (66, 0x134132ac80bd5f1060972b2128e02ac465c5e8bf29a09356404724a72e4b944c94700128da0aecbbf4d0496b947056c9c0ad50f95901cc97277162c7ba5cac15710ccad2e895a5ce9ec02b480d0eabc55d4c4d02a00944b980e972af54c4cf2680db5295a8a6267538d0b268275519d4ea52b592e60328cfde50d3da9875a13e4c3a71a144d04a298457d30eb525cbbd4a37fe92a60120488a409014812248f081d18d6022eea34461da87c70d080f0a080ac40038c7f0798f98d29ec0e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19872 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 0, 6, 7, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x78aea0c0babd4c355b49f9e530c40d27e6dea2b53d4569798a24f15e50c4e44bc5751605d60e81c11d03c132259d50ce20e819cd912cda8670b4100ac8c67340d777bbb12443e2d6820085dab773a98d1740e04e66435ccc873931506b07eae20f05bb558a5c6d66a4146d4825d765e03583f26d3112da6221c2948b385dd670bb0df1785bb55836988c61a4a4c89681b4c45b225c06d3114bb2ef9765deb0168f6ce3c8986b9d3e35634a0806b07f0983c8530d74a5c6fa6a4144a1a44580ba5301749602e96cab89580ba834123d693f3ed0486980ba63385db670bacce17819936b301752655c4cc05d458692430d24d644b3ea19c358c916b0174d602e9c8003e588c81b0175361a484a19c1580ba7a1f162),
      (39, 0xd60fa1c41dc3c57c14b8dc2d4828600ca8bf498a6b07c6627269a904fbfc8137a8ad8f515ade6289bc57f5313914e81dfd912cf32259c7332d6e665b1fa4c43f4987605d48fbc6f94c359b583c678ae58a61ac9a503eb583eb461c9af15cb52e3853520a050d226f1bab5f2d27bd9abd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19873 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 0, 6, 7, 6, 3, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x7420d30614d186a46ba0bcb881ffd06110de628d3cc51c871bace8523dd083042a113798a3ae85235cccb13a105e7e9312fd264dfa4c93f4983529226a6261538c9341843c830a3306146d4a69b294914742926e82f29d0831c2a11250cf0b032189d05e4399909829ea8c417fe0c218418516494e7ac3505615088c2a18a61a818bb2ef1254b73413424e32470610b20c2893326a54952dec34e6d86a02c2a11050cefcc46369869caa8674e854312c418ca0c214ae51c35b2706b64e09765dda409134812050610952048aa4091448120890240d2048b2409058611d10c23a60c2a3ba149585431ce841961047cab4ba356973cad2ead5a5da2b4bb3830a9d06151186a47b0d49382b62ae841a9d083240c7df),
      (8, 0x8a0fb2a6261a0c29cbcc53b830a7512277186a4aba0bcd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19874 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 6, 7, 6, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19875 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 6, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19876 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 6, 7, 6, 3, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (35, 0x1241c9a5e3244b56d7952d34ad28515a509ca44fd61a923061446244f04a44f09489d7121b39863cfc90d41890c86c31e724e94d2b4a128d0778971afd2e34d490736918beb200f1a3004e25c9d94b956f1e036e383e5c683bd8b0d6f1618b23004c4589a4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19877 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 6, 7, 6, 3, 0, 4, 1] 5 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (14, 0x268340cd806e9a0f833302526604bccc0968913bec3525a683df4d07b09981353117a5cc3344c45eb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19878 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 6, 7, 6, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19879 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 6, 7, 6, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0496
