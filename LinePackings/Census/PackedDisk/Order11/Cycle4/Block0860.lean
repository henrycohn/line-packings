module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0860

private def images : List Nat := [
  0x1a0a122457d19040a8e3024a23051a1006625f2509d4200cc4c64a122060114fac980228c2441f2ab448538c02564c899cc408048d15201188119d1a4d6c7194400ab0448ce81002436b2509d4200cc5ce29141c40198bacd2a8cc046506971a0e3490205584500ce200486ce0a02a20232434b8c06194400a6e4426e60d31a008a3c9f1011541a5865c054718124118b80aae302482326e0556613088801f1011521a58604662332855b90e80a8c302482281179152a8ced400903090e6d66b00a0a2224eab4e023902342755b4717266ca80cb2ae60ac0c26110f0326233a855c1006448a9d4677a00b14dc604104602209b8c25110d9c1834ba80228f3882ae309444369104dc6128886ba60ac0c25110d74c54618104115270a8c3020822a6e151860410455622930c07208a8cc546180e4114088a4c301c822a51151860390455222930c07208a000506180e4114e90a8c3020822a90149860390453a82930c08208a01206121cb9d19470a4c302082280e149860410450242830c07208a20206121cdacd62820c0229f2a324a8808ca0d2e3466c1a5f401147941e022a834b0d48b0697c80451e4d51df5880891c9aa3be91011237b5478d26022472828edabc0448e5051db4780891aa51011941a5c601188119d3aae0f944045506961a0b999d460d2404162ab8c09208c9ae26755834901058a8e30248231cc328801560890e4c4be91019655b8158184c2224e582b03098444850710066267450251119942adc8045834be40228ee602b03094444a6c051c612888851809b8c2511109b0157184a222006026e309444400c238c244950a09c861804ac1529ae26751834901358aae3020823173051c61308882e60ab8c2611109ac5471810411837b131a4c065940b04dc61308880162938c08208c9c4146184a221d3882ac309444381104d86128887100a81848abdb32014e309158366e9b0698d00451e337997560d240384861804ac1529090c3009472a00011c61220a6cc02430c024dca80d8e4c6930196513a80332498a8958bccb9b069202717997560d240022f32e6c1a480201ea856633b51488a6b301c8232b114d6603904602229acc07208c00d897ca2032cb35828e309844426b055c6130888009311a155b5e82022a64aa33bd1388aab301c82300060d2f8008a3ca20a30c25110e8cc146184a221d1982ac3094443802900cc825ea200008b0c25110e,
  0x1c2430c02424aa4c047184862a15700903090c54ab558a6e30208230489008ca2a2e30094121d16cd66044126184a221c204cceaae292b40c238c244950aae62a38c08208c8d0136184a221c08826b3098443aaf8808c98d2b355f1011521a586a39834c640228ec982ae309444429104d861288870900ac94471991644ca20055722517cc046546959a2f9808aa0d2c338d0200486d64a8aa60232834b8ce81a48102ac228ce6204024e2aa025071848a34ab6a05581812511cd81a48102ae2284aa180464669702923090d8bcab13286011d19a560aa48e9c5633b22c32880155c8940409d1c651189342440090dabd424398401ab35c68f8808c98d2b33e33011951a5660091161152a3ce66d40254df1490cda004a9be2920233119d52ada803e20232634acca64c047506981a066204024e8a7d186510029b9105c1c34ce80230e684880121afa28559900672d316404a718049518933282011517c9066c802451f1511a6056481388a899d41008c4c64a9a054718105118254cc023229ab8146984893cab819b5009127c544a00914094e64ce264cc023a29aadf19808aa0d2c30910200ce5ce8c]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34400 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 4, 4, 0, 5, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34401 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 4, 4, 0, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34402 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 4, 0, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34403 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 4, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34404 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 4, 0, 5, 5, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34405 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 0, 5, 5, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34406 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 4, 4, 0, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34407 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 4, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34408 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 4, 0, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34409 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 4, 4, 0, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34410 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 4, 4, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34411 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 4, 4, 0, 5, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34412 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 0, 5, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34413 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 0, 5, 4, 0, 5, 5, 2, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0x68b568345ab83c18ee121a4e0e8b4c06c5a543201fc1600070a0d1b850690428346c141a40090d2184869182225e80e12f3068b5c82e448c101436060a3f03051f010292404000600911a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34414 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 5, 4, 0, 5, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34415 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 5, 4, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (16, 0x1c09570d831e06a3df2351ef819109a8c884d862183e2f08d716000c098303056000c280c2113060689084c04442682001c1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34416 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 5, 4, 0, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (38, 0xa41db2520ed82887709388cec9c47464e230e238d7411c6b889a361a4a1b04238d7311c6b9c8e35c2471ae0238d7291c6b7c8e35c844092d240dac05069702834b4141a5b13075a11c6d308e366a471b4a2204cf908056c8202b03e0b041f057f0f82c0c7c16043c0b5e1e05af8f02d887817943a003f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34417 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 5, 4, 0, 5, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (73, 0x471804238c1811c60accc319a471802238c1711c600c8e305e47182a238c1491c60048e305a471828330c6211c60008e30584717e6238bf211c5f948e2fc66808e1330e1d99871b8cc3878661c50330e3f19870c4cc38b8661c320a0b608505b14282d7e1416c0320bb60485b2c242d986215c213075b18429748e30cc471856238c2e11c61b88e30da44099d238c3211c61508e30ca471855090b6791c618c8e30a647186221008017c03f4b41a605a0d2c2d069716834bcb826f0560d6b2b06b795835b0ac1ae0560d712d069996034d0ac1bda560df72b06f895837c8ac1bd8540077)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34418 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 0, 5, 4, 0, 5, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (78, 0x10443d48221e940110020887a10043fe8021fe4110f320087ed0043f47e22c33912369b88e889c47284e23962711ca9388e649c47304e23972711c61388e2c9c4714870a3c458d1f21c29210e148e870a43458d1da2c68e9163470851691428b482145a3d0a2d1c8916ba438514a145add0a2d6c8516b541103720881b500410882206c401041a0082090440d480207f40103f1f88454f83ede7c1f713e0fb81e87df4f83edc7a1f7c3d0fbd9f07d84f83ec07a1f62320e601907448c839a6791a4d3b88aa9d42a74ea15304e231627118b9c46c6c9c4624711b253911f11c46c98dc46e26e23722711b29388d98da35526b2496)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34419 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 5, 4, 0, 5, 5, 2, 1] 4 1 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x11a2b804e233a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34420 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 5, 4, 0, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34421 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 5, 4, 0, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34422 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 5, 4, 0, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34423 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 5, 4, 0, 5, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (54, 0x15e188eaf0c455786232bc31114211fca108fd57862babc31595e18aaaf0bec5685fca542fd12a17f0950bef4a85f92542fcd2a17eeab0c3955861d2ac30ed56187aab0c3c55861baac30e12a17ea950bf64a85f824c01252a17e2ab0c3655861aa4c0121461204a108ff54847e29c250d4a0020a5000e528007a940035361178a308f5508479a7e44553a181c990c0c4c8605a6c231d321830960a994a8606a4c01412200068e093b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34424 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 5, 4, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (50, 0xda37d0711bfe368df39e465fd8a25a247199c238ccd11c666c8e3332750bec238ce191c66f89a33ba4d19dc238ce091c67088e337a4719bc238ce011c66ec8e337ec21846600e1391c66988e33524719a85f871691c67bc8e33d84719ee5e0a18aec0520820280b40caa5a0655ad032b168195ab40cbd5a065f2d032fd6819c8b80062238ce891c67408e339e47197f5b8dc8ad0330164194eb012d6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34425 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 5, 4, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34426 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 5, 4, 0, 5, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34427 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 5, 4, 0, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (80, 0x6b8c82b5c736dae39ba661cd46c86deb5c70b1b63032db18186c869417050f4ac22be561164330e9ab5c7308ac22d4d51d85690c0c9584580cc319c471811238c1c91c60dc8e30206618c5238c0791c60e0cc3130661887238bfc91c5fdc8e2ff04717f6238bee11c5f688e2fb64717d965069d99871c0cc38e4661c84330e199987174cc38bc661c3420808c34401acb826f4560d722b06ba1704de4b41a72cf0aff2c069d95837e4ac1c04560dfc2a003c33450095620a4ab105c55882f2ac41459a27feab105055882daac36f55620b0ab105655882baac4155941a68ab0d2849803597054c52a1d6a950eb75f8699b2024518e13b2930098)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34428 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 2, 0, 0, 5, 4, 0, 5, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x86a030c35016614989909250272ac2c419a19a0a91a6ca0d3765069b32834d5b62fc0db17de6d8befb6c5f75ca312ae518ad728c54b94623dca312ce518aa728c48394629dca311ae51892728c41394620dca3100e518866f808ab643579b21abed90d5d8189b840c4dc60626e503135f68803734401bda200d4d1001a7594484016501d65e60eb2b27802cf8b958589fabaa6e5615972b0aeb958579fab3d8ff69e97eac9dbb4bcf1c4572ee228c27c07a23e03cf8c42b1cfa0a807c06172fc34bd7e1a5cbf0d2c67858133c2c0d9e15fccf0a3e7b86623dc3219e83320e22f3d7115cb3cc6a39e05710db350f77939336cd439da5e74eb258e740fc23a08129ca6d20eb261c741024394da45cc4216e5368f729b49b94da21ca6d12e536877115cc38408cdbe0684dd0284),
      (72, 0x8e982bb9586b23a676ae561ad72b0d3395869dfab3cf256ba07eac9ab88ae35c4517d22312a7eac9a484a01e1ac0550d60237eacf4388ae323a8188e5425c72a1303950975ca849ee5425072a12747d45a63ea2d0e22b8b71145eb643781b21b8cd90de16c86e3b9471adca38cae51c6c728e33394715dca38b0e51c55728e2db958709cac386e561c072a13cb9509e9ca84ef1d2d818d1d143956169ca717b195beb87ac66b88a2ee32b7d10f58cb71145d4656fa61eb198e228bc8cadf543d6329c45173163e868b1f3045529f5cac37ce561bf87ac3d449c74a210ec10f587b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34429 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 0, 5, 4, 0, 5, 5, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x92a8b2c954591da9691195beea3b88dd112d2a3ed7831f6bc08fb5dfb95084dca8428e54212a1a0a5d0d04ea80a0ad066867729c5dcfd23aa4458d53c69599d9461b94635dca31a4e518cc728c69b946321ca31a0e518c6728c64b946309ca3180e518bd728c5f39462edca31870313738189adc0c4dd20626b903135d8189abc0c4d620626c13929df729b5d4dcdaddca6d76e536b5729b5cb94dad1ca6d6ce536ae729b56b94daa5ca6d54e536a8729b57b6c6169b630b0db18596d8c2bbcc6691b66b30db35996d9acbb6cd659da45213316f5998b7b4cc5bd2664be13425559992f7cc45e22622f0f311786988bc2cc49bc6624de13126ef978f64cb55a765aad4d2b56c26506a0b283501941a7f27010c938085c9c042a52195b290cac948655c9c094a4e04a3270250),
      (65, 0x14a372a72a112b950871ca843725516c92a8b5bb4f975da969322311b459a794eca295b21bc4d90dca728e1d39470d9b21b80d90dbe728e17b9470b5b21b82e51c306d8c1136c6085b63038db181e6d8c1036c606db6303ad90d606c8695b6434a5b21a78db186c6d9aa5b6cd529b66a8adb35476d9aa4b6cd511b669eadb34f46d9aa336cd3cdda4920e5422f72a11839508b5b21b90d90dc9728e203947105b6304adb181f6d8c0d36cd531b66a90db354372a11a364378dca388edb1823a411b8c656fbe3ed745444b4b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34430 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 5, 4, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34431 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 0, 5, 4, 0, 5, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x6c86b13643585b21a7b3316fb998b7d4cc5be5b630bceb2f3272b0ad55ca2deae51915f34f0af9a77d7cd3babe69dadb35886d9ac3b6cd619e05670db3529ab9456ccc97ce664be53325f16d9acfb6cd67aae439f6316e9998b784cc5bbec64bcd3325ec9992f5d7c5e86be2f475f17a2af8bd057c5e7ebe2f3cdb17bab08686b643479b21a3b610958a892cbd7cd3a2be69cf5f34e6af9a72d7cd391b66b00db357fa614629205c7c902e2adb17fa6d8c2ed7040d2b822ef5c1013240d7f1206c049035d6471a4d1e05b1d682c32a61fd1530fdda987f85545d76ae51926d1aceac14efd3cd6129e6b046b4b45368d59d5ca2c4da3599572042aa8bae5545d6eaa4cf5552679a78bda53c5ec69e2f5d530fe7a987ee54c271aa61381512626a79abe530ae9298518eaf0b33),
      (7, 0x57c5eb2be2f575f17aaaf8bd4b6c5ef1b62ff6d90d21)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34432 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 5, 4, 0, 5, 5, 2, 1] 6 11 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (27, 0x5a82658a21dc06b4b42b48d2f5a46a42cc160e471af9238d7c1206bb08e3580471abe238d5f91c6af5941a74481b42240db81206d3490366f6400fd1e05b00f82bfc7817903a004053858e29c2c7d4e1636a10a5e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34433 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 4, 0, 5, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34434 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 5, 4, 0, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (32, 0xbb0aa65ec553ef01dd3761549240d7f8202ae48e360ea70b210a0d4591c6a2aea3536080ac6250d8291c6ba48e35c6481b0b240dab5cc5e448e369642015ab8045f0f82ea6dc00724a1b06b68cec2ec057942157ca30ac850855fa8c2b1d4e1756a5003a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34435 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 5, 4, 0, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34436 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 5, 4, 0, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34437 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 5, 4, 0, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34438 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 5, 4, 0, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34439 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 0, 5, 4, 0, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0860
