module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0306

private def images : List Nat := [
  0x7100b4d6c33ce2c85ead9180f40944bd66d8180f409447008685eb26ac69008d2a28978b12e01850ab8974b26a00895bc0cb6c9e8201c99d9878d1420104ebd58b4ccf100895bb8c95c1b201191b284fa224612acfa200d91a0412291b2813611c6008d7ab8899b22a011d78184d9228a0119450a0f41a56b18088be932b46b01a157105362ac8008146bd0b2c4f350acfa200d91a04128087c6cd2ccf540a91b2813611c60104eab1574ccf12019091857a21ea2018e818579228a01194509d241a1610094928d77a1b023275701503091610094920d76c16e0091231150732b65080cacd173c4af1008a450d67c9b0100cab30949b930100c8b28948b26e011d03099242a96011c234a08a5dab0104e62ad54ccf1bc2ad9180f40944611d65020811a55b2853ab00971206011c6132c8552339d947ab989810022004c740cbbca882326e02ac61229101206131c855a755de43aba096100681009ab9879d942710099d9878d1427119580152309168da879b149710022004a638c9ac2f22004eac0cbbc9a801186855d2bac69bca0da180f409449180d7d0458a2ca0118683ab2bac6901186941d4bac692004cab8c9bc1723004eac249bacad100caa4911bbcad23276501c811a1530050ac90bbb4af10092a214db3cf150813ab087bb930100944298fb44f30090434a8e85d6d011d23099442a36100ccb2913a44af100cab2251a3cad0119581857921ea3004e9c2e9aacad7119002ac6122930118675670bac697101362851b228661011b284fa224603094509d241a161100ca28d6921f025994501c811a13231d65020811a5530810b3893a312a3080894094b396c040d57105362ac81100aa20d6941ae50812a10d663930730958015230916b30937015030914038d620a0c522552004e62916a4cf1040ce20a4c52297a2051b2813611c6950cbbc009711820120c11aca449f50119030a92429f7011c2342a895dab0008683992aac6961016a08d2521f02598a03a62342a9231ca042a234ae9008ca2424c75537232ca03a62342a901186152c8549f12399002ac612293232ce02a86122512598e02a8612251100cc52256a44af71013b1855821aa0284c2190e84af433a0404ae2451ab8100eb1855921aa60082a59ca944e970086b4d90aac6980086b3992aac691180853094b3a70341d20118812ad500946232d075533018502290e65a7403094119ca442f33081283895b312a1181582097929ec3004e84916aacad100c8855d2bb4ab100ca44a16a3cad100c8941d4bb4ab7101581857921aa7008685592bac691181092097a29ec1181242894b322e0100e81855921aa,
  0x9dead8180f40944008c8b28948b26eaa473b31d1510060118e818579228a991807552685d6323996801523091425196701503091270082342a895dabb118a03a62342a903096a08d2521f0b118055222449e7611c055a62452270389581857921aa1180e84916aacad1181092156a34af30808941d4bb4ab1180eb41149acad60082552687de27600825522895de78008eaa57338db7656f15080f41a44050d07105762a680309091857a21ea54ecfa080d41a0492eefa181140984201d54ae071b6f201193b28517a286008d0ab8974b26a81804756ec9a46b01048a48d66c16e008d2ac0975b92c900d47b6f12ac69856ed9180f4094450ad3ab0097120634804742ecaa46b350047424cba46b0088eac0cbbc9a820209ab9879d94240a8dbc80b819c43024d7d0458a2ca4d46bbc1cd91804101517a0c56d2f20088cab8c9bc172010489514dbbcf1231d002ac61229364c8055a22451e7201d362851b228620191b284fa224661276701503091464c80759268556334004756ec9a46b01048a2992b3cf11008ca28d6921f0239965020811a55232d4501c811a13a30807592684d633004894094b396c9b08075926855632327670150309141008aa20d6941ae711968015230914b11947015030912b30807512684d63a0911b2813611c601a0e20a4c5229791a8bbc009711827308085926955630246bac1cd918040184a2424c7553701206131c8552f3038c225a6a652298008eb1855921aa0094c2190e84af450804a490cb44ef9d4f1b298f40804040c223aaa65a692004a638d4b4132aa46bbc1cd91804730808552695d63b308074d2685563100d242894b322e100d092097a29ec100c853094b3a7001182341c895aab0008e81855921aabac69aba136100601acf8a0459aaac5dc69aba13610060104a9518fbc4e90104aa31d2b44e9bd1a35c24971006b52279b14971002b51a35c2497100601195718578224ab4e27ab1497100265ab15080f41a443081643db4895720119091857a21ea2326a03aa2342e90120c11a4a451f7710169a57138db58100eaa57338db76008675670bac6955a6fa080d41a04b566f5080d41a046100ab467479c6901050bd5cd5a4f3302907105762a68302507105562ac801050ab9975a4f36126a03aa2342e9b2a6fa080d41a042020c11a4a451f701050732b75a4f3bc96fa181140984201cc11a0a44af56100ab4eaf89c6961276501c811a152398a042a234ae920195718578224a2300ab467479c692380a64eb689c69bca835ba0961006942eda180f40944b52478b14971002018509b8954b2ca3004eade134acad100cab51138bcad,
  0x3080894095b396c1100aa20d7941ae742a02592a64ce3100caa221693cada5a4a121e0341a53005092156a34af95a90321a0129e584ae02392a654e3732c4042a2349690118235a707556945a8a149e0341a5742e02552a64ce3452ea149e0341a5652c403a6234169952e8141a033965b328403a62341690328403a6234169a4ae40322233969952ea121e0341a5008c463a14b4d2b008c4659d2a452b0118233ab285d6995ab0321a0129e560082559d2a44e90524a121e0341a52326055a22451e7ada6f5080d41a04bac6da4a0f41804]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12240 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12241 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12242 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x515780c07e6806dbae02b13917b66d0b93d245c9e962d296c15e8678b3db4057ac361f4edd15eb068af584c0c899c2bd61715eb078ab20345590102ac80a0d6ef18673c9c529550177382143b4b09d6b7c4af04a26f710032dd309bdc4420e1ec25782306b8fc895e09018bb042471bf0bb9c98190f7c47eaa0065c0102883d089d55c420a3a2067590b717c01975a03e9db01e5e610d76a4019133c0cbc921dde610e27350713a5037c6da01dd680d6f308673b60319cd418ce94051e2605dcebc2dc5ee036dda0af8fd0076ea028f0f413f0f908b17c04b9d64117898065ba80276ed0458bdc20e1f20ff3af077c3d035c7e803bc9201c4cf062f3082d8db41478a40a42010321f082638241178a4070e09032e0181441fc09dbb0036dd800ee0180a41fc0387c200851e),
      (9, 0x315da60c67230c939341455d4324e9819273f0c578745eda0012e753)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12243 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0x68c9783367cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12244 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12245 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12246 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12247 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (12, 0x1360ab09b05504d834226c19f1a9baf0e3783c6cc11c3768151b304d8dd8d5c6cc13c355185)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12248 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (81, 0x54e67e2cb588949c5a4b1e4084fdd7827eeba149c5a0adeae654e6842a734515fba34a7e9fe52716c2938b5957be20afea9856f5752af7c493f74d89fba6452716728bab61539a20a7e9fc52716a2938b6945d5b8a0ea884ae13525709a12b89d095c4e24ed48e276f7713b52349dbdda4ed49d27eea413b52709dbdfc4ed498276a5113b7be49dbe0a4ed497276a50936d4949dbdf04edf0426da95121b8a88ee962486e2c23ba59933b5888ee95c4774af25b70992b8a1090ddde49e22124377891dd31c8d6c8e45c29b22e14e911070c76863a434f5b11f76190bcb7483ed8240f7f01ffbe60fbdd007beb003c73121da1b60ebd4f444ea9a39c1d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12249 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12250 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12251 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (74, 0xa4e2ea4ed4af276f88149c2b0a4e14c64e67b42b90ba15c8650ae43084e13e42714420f4e0507a6fe83d38641e9c212db9250483a27c6eaf3f708c2070f44f8de288042783fbabf8ebb924fda95e7edf103ee9c31f74e10f8dd5a7bc1c33d214e9e7b72cf0eaa27738d83b5c6c1d598d0e8e3dc73f72f3921e89c7bc50e0e1106f7867372dc89b615f4d8e39a69363c35fa959abdd50d26c8e68f4c733f7789998b80cacd6a64e65f2ef74798c9568c4ee806177f0303be617fcc4896ea7a5ec36c2efaa6971d600b5a9445ad4982d9a9296b5284b5a92e5adf052d6f7c96cd4a8b5be085adef8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12252 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12253 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (85, 0xa5751252ba90a95d4814aea20a5751151ba991c77c0549c22ea4e11851ba8fa8b3ea140ea24a1e13e50f144281d44140ea22a1e27950f14228784d543c4e8a1e13450f138a81d48540ea409f452a3e2f80a6fd54530e2ea9bf53c4d7ab58ebb84d3de95e9d66884c38b6a61c5a938e9fc9bf5444d7ab72653ea130e1589870a64b72d5a5b98d117e5089772194bb90c25b96992adb967565ab373bc79c7babd24dac09477b449bbcba49b588d1e96667ee2c48b3452459a111cdf1090716b4838b623dd3fd18dd1a8e6f8946fabaa31d530eacb4c8bf01038f756a1bc0e912bc268a668143704d21b82350de0a887d18343704ea25783d11d02a86e09b4370472238d5d0fa30a86e09e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12254 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12255 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12256 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (7, 0x2a9c7b953f0cea871cc5438e6a9f9ad54dcf9ca6e7cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12257 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12258 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (69, 0xbd55ca64239db211cf594bc36c94e9a64a7402f55735908e78c76cd457589a177bb458c900ac5cd2c6214b030f574c389e54c3d5d061eae930f575d87ab9ec2c73f5eaae98633ca9828e7eb57822607b87afd6b817cf044b4dae0597b87af5575d7aaba4bd55cf5e42b9a25778c389e4eb156135deec12d5e09175e37eb9caa858ab0dac55834319dbab0480d5824042bf6e996af046b8f0f6597b88adfc7e56ceda0b150cf56f9c12d5e09569b5beb3f696597b882c5585d5f899cb1560f5824052bf70055f87beae907a56f9c9977d55d58eaa0ab851d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12259 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0xccc972cb67ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12260 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12261 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0x19f900ace4d2c6654b03373d259b9e96cca96c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12262 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12263 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (12, 0x3560a81ab0538d583366ac199681bae34f784da2c11ad2e68168b04d345c151a2c13ad05183)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12264 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (15, 0x37bc80db9ef66ddf7976e7bda36fb581b4ead2da756b3c3a9e21389e5b2ee48d8e2206bfbaa359d4adab6c78d4a55a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12265 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (15, 0x39bd5fdc7ef1edfe117597b97b95c041c88536e3db91713b60b85cb75c0c440e062216fea4eb7f527162ba90dfdefe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12266 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (14, 0x1d6ea64ecf56974fa572c574d9d0e2ceb15d32767ab63add47dd4ef66e9f4b158aebc3a1c5a162bae8e7f573)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12267 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12268 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0] 11 2047 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (61, 0x102cf5b563761bed99ee02e42f00f2037e771527599f930e2d2f4eb118079022cb0541658336b2c14e5960cca5add716582acb2c1a15960aa2cb067d2d6ebcffd3817fe9bfbfb0c74e8e398fd77247e77779fb5238fda91a7edeee3f6f76bed997df0dd1ef9c73d7d6ae53eb5735f38e76f9c73c7ae74d3d73a01e9bc36f86ed178f66a3c0c4d1eb9c9af4dda678f6803dd3919eccea6f5ce987ae73f3caaba9e9bc3af3edd77955783c7b369e06272ef9f9a7778443b78b81dbc972ede4bc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12269 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 2, 0, 1, 0, 1, 0] 7 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12270 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 1, 0, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12271 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 2, 0, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12272 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 3, 2, 0, 2, 0, 1, 0, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12273 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 2, 0, 2, 0, 1, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12274 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 2, 0, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12275 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 2, 0, 1, 0, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12276 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x15eb058af58440c88ea2ac80b88ede743f6afe23b69511dc0687ecca43f6bea23b7550fd9dd88ed2fc67667a33b33f088ec787076d4383b0e1b210d0d908786c84442c02aa30a68317d3e284476bc5bc7f00cb7971572078328d140e101629c4540643a08a7115c3f7e7621b6b90fdf24886dadc4c44ee1c187911ddbe88ee6b447792623bad0064476892572822fda623b7990fdabc88eda34476d1e23b80511dc0387ecc9c3f6be223b74f11dba887ecedc47697623b4bc0a3c4b886dacc3f668e1c1d990e0ed287076cc383b0a1b21030d907e86c84143641fe1b21010c0eb1858054c281ca060775309d37c84e9bec223b660f1b0c08bf6b045e238196f320ca33e03647801b23dc15c56a0ae12402908200ee010070f8209cf2903840204c704028f1441183fc0643a1),
      (34, 0x146a2511db4988ee02c476ea4649956324cc3051574c383b4e1b21130d908a860759c281cb06048bb09d39584e9cb028d45806c8ed1b6e1b01589e46daef209cf24301f970515778b93d2a181d3b1a28a615e8660af43421fbe4b19d9a189889e43830f457ac322bd607)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12277 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0x213a76f09d3b6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12278 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12279 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0306
