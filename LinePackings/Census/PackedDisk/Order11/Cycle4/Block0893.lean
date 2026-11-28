module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0893

private def images : List Nat := [
  0x1208033a8b8c9802204674e2bab59195144038c2440c4009126be8a8be545100c3090fa008a8cc6961a2a01193a8d2e351ea9410269804a32125100e30900a08cc8ccab720cc1008aa45f244592a28807184850984019d54ce2660804549f58204871804646755c5eaa490269804128c0232714d5c0230c243aab9c4d020048935f450a04019d55a66c55004646634b8c012880332698be0f95144030c2401845527119de8120c022a4f8d1820490453e276d40c22ab388cef40906011947c66b0304674ea55c10021848855ab9b802511147b4f19be32a288061848151860115093d22410066522f92804408ce9adb58008233a755b6087c2545100c309024180464e2bab80f84944030c2451f09288061848abe125100c309040090a7d5b38188030910ab57370000229f11a58601208119cb9d5a2428803323493c04408cc92e3470088119d45c66d718801220dac9515b6b371880121f484944030c24456d9d1c6200487d6125100c30902800ce5d533611f16526b320402008c3090e5ce91120c022a0fac9802184875171932b274144030c240044019924be0a1398601152a4520008cc8ccab72048200cc93eb050082332345cdc8200c243a8b8c9802290233a349b5023008a83eb261006121d46ce2b20186121d0a4d60130c022a127a682930c02410a7b854618049215198a8c30090429e07808a9446961811119949956e40094720469317112144019938be928008aa3c6961a4a0119488d2e3090a200cc8d1f2011c8119958ae6f9008ca446959a2b33a7460d24045667524c1a480abc0454a076a0547808a940ed409503beb2600891aa077ca8c0112333a081009462a4a1308033ab34c4704beb2600cb2c2a022a4f1a58654804652234b8d3151860120a4bc4861804555f1946634be8c01147102b04115279da08008a93c69618100119278d2b319c4009106d64a64404552477a04e341020128c5484e200cca263250242332912adc814406652497a88241804549f58b1b03beb2500891b8546180492931121860115583e4e81db59280448c025100664e29789d461804821521468c3008e42a4f9008aa446961880a38c24414d9b8546180482152a0a4c3008e42a024414401a8e64880718485560d9a04c3008aabe32409860115583e44038c24424a6d5f132e7460d240008e408cc92a342024c3091053a9115186011c85485401992825ea200526180472150,
  0x8081848951ed5900e30910955ab12144019959c5f49008a7c46961a8a0119198d2e3090a200cc9d22f01208119d49ada022046656335b8ce2004a936b148088119d58cd6d651440091093cec5008e9d469818ce40804546926c2a34cdcc0114793db5820440196e3080454a356a040819d55cd256d2514080473147a31440091093ce0628801221279c40411547ce27682aa2327119de804c8aa45e33b50b90d358380461d5101193a8d2e351e022a331a58603c04546634b0d580d337300451c1111993a956e449f1a3080408cba3c04646634acd47ce2c2010232d862004a942af4c0123090da3cab5d469941c0230e0a11538bc676a1c62004a936b14a84401a136d52e120067b6ab9c08251804751319b452019edaad30230c40095493e29802ae2313338d625180474e29ab404309109b6ab71e6f8d18a009056188012213abd4a6008e9d469819c620048936b15028454a2f19da88190201153a3db0138c0232934ad751a6707008c38900341b55cdc41208033a8b9c58251804651319b8735a6ae800cd2c5349b0807184a61880122557c5514ca8c201c6128483008aa3e33600c4009126be2a0480453e234b0c05008c8cc69718131a62e6008a3c5f3a3080408cb10248229f489da07c64c2010232c8071848849b55804c3008a93e29abe515100c309024288033271a3c048204674d7568088119938aeae]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35720 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 5, 5, 5, 2, 1] 7 78 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35721 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 5, 5, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35722 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 3, 0, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35723 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35724 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 5, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35725 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 0, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35726 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 3, 0, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35727 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 3, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35728 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 5, 5, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35729 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 5, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35730 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 4, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0x1829b80c14e4050b720285b800400c004118c010036)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35731 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 4, 0, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (8, 0xa0673048339c2225be0c09980787ae0303b6c14425c090b2e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35732 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 4, 0, 5, 5, 5, 2, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (16, 0xe854686831c43418e605093702849a81424d80a126805093c02849d81425040a1280190c290b847400823480a11e4010009)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35733 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 0, 4, 0, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x7c2df43e16f81f0a83)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35734 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 0, 4, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x843984421b28210f49)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35735 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 0, 0, 0, 4, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (54, 0x684af8362a351b151a0d095e8684af62a219a1511c78a88e38544710490a3924851c11c692452401e29200e228fa89147d3c8a3ea0451f4e260d28128234454431c291f8b1511be0a4813c5446f62a2376148fc512428dc8e347e310a5c228f990f400c8861d6441169d1f04bd0f400b87601f834257f1c94188d8a8cc684afa34257e1907c40c4296c5c11bc2d0f7a150ffd0a47e144e14b6241f54120fa90907d4c483eaa220033)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35736 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 0, 4, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35737 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 0, 4, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35738 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 0, 4, 0, 5, 5, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (35, 0x1a423082818e86908d33484779a4236c2818e2140c7934846d05031cccc1728660b3e32852318c68e4be15925f0b7530053e17c2954be14f21d0a9c0e854d8742a3c3a151c5d16b72e8b5b1745ad4b045ce5a234b2d11a61608d04ac3ec2561f602a0fb114920fca090844e27f0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35739 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 4, 0, 5, 5, 5, 2, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35740 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 0, 5, 5, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35741 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 4, 0, 5, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35742 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 4, 0, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35743 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 4, 0, 5, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35744 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 4, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35745 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 4, 0, 5, 5, 5, 2, 1] 3 4 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0xe847d07423dce228dc7115663789081bc483cde1f206f0a053785019bc2810de14046f0a0d3785061cc2688de137a711493388a489bc47b4de23d66f11ec3788f51b4002c6418526b0a27)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35746 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 0, 0, 4, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (35, 0x2903cbd4e1db6a40f5c410537a0829454614e48208da508639a7c9fc13890849b1f624c241fa5c7d812e3ec28f0a6d499098a506c6126425c900b2e47852722c7ce910006c8c0a1d458fa6a2000250e1bec8500334106742042e30fc14f47d0ce73d86399e02368ec14f2750033)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35747 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 0, 2, 0, 0, 4, 0, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (21, 0xbc0f595e076d2ec3d99021710b912085b8fd32dc7e952e3f36971f9a460568a1401096a3504af1f995980c8ac47e715e3f2eac13484085c81f82dd9541f8aa99121)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35748 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 2, 0, 0, 4, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35749 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 2, 0, 0, 4, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35750 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 0, 2, 0, 0, 4, 0, 5, 5, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x7a89e53d44f25ea2790f31e9e798f4ebcc7a71e63d24f31e917213f28e49f95e09020f0480f77a4080c83cadda1632ea2eb4751efa36cbad1d290a6e9485470242ab990c15c090a8e643126785b8b909f992836323927e61905b8b8c6c659e1e56e048536fa06e3702c65b67be8d840dc6ba18935d0c15a8010cd31fdf578fe4abc7f2d5e3f94b11fce578fe42bc7f1d8e2328c120e060906fb0483858241c4d0145c60906f30483759e155caf1fcc4a0d8b2cc06599e1d5cc120dc660a97acc06555e4000af2002579000ac480155e3ffeaf1ffe63874bb0483c58241e0c120f2609079b2857d18241dec120ee648b53abc800d8e34a4b301a262072630483b5862c64b301a14386fba1c37b50e1be2870df2578ffeabc7ff18241d8b301a05980cfacc067966033abf0a40),
      (31, 0x41047a208217304120b8207c64103bce061f32bc0acb588fe6bf869de0215cebc09235890023f86631fa1930e41f85578ffd3e4bb0df690f8f7208e7da43f3dc8249ee4126f720947da43ebdc823df27bfcf347787b9046bcd1d9dee4120f72091)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35751 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 0, 4, 0, 5, 5, 5, 2, 1] 4 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (4, 0x8507cd42402120e41d6a99119)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35752 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 2, 0, 0, 2, 0, 0, 4, 0, 5, 5, 5, 2, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (79, 0x3a8ba8a72fdab3727166bb0f535d873a6af0eb1d816c90c0c1cccf0525c7dd4df606195b6464b8fba5ae8550d7428695a8e2cb506a25a834b2d41a696a0d3cc0359256d7d52d3f0895b651cb8fbae5c7438d7423b969f83cad47ca3e5b8ee427d594389547cb6fe4cb4e6d7621d92ac768c83ca58e230ced0b1a7517533a8f7ba44ddd32181bb8f96e1b405195aec498d860826bb12035d88ca3b03531d81a68d8819b7d8241be81c6d743136c206db5d0c1a3207d31700878a80b8c4c049e204bc11025ea8812f444097a6204cb510265e88132dc40997e204cb910265d6388b38b43aaa204dc71026e0881370c409b8a1c2a4f0c024a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35753 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 2, 0, 0, 4, 0, 5, 5, 5, 2, 1] 3 5 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (58, 0x1d44551218185a9aa2eb5d61726adf551d817290c0c252d55da96ace33d695ea7b9d0d2d59b5ae717f35527da83a25cd5bea6a0e8994f73a0a607f852d59be90a4cae421d7a33d4f505546e4cb01ed7585da2b44e8c826c98e1d2ced0a437511563a892e684f56f2181bea0aa8f32857d5aeb0bed7585e8ec0d64fde345922e3d3d697e9ea4c8b5ce3022a0746e421d48812fa44097d6204cdf10267388133844099d2204ce310267263874a4e838aa204dd90c024d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35754 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 2, 0, 0, 4, 0, 5, 5, 5, 2, 1] 6 47 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xbd14aebd44ef1ea2776f31e84798f41de46f42f2379f7735aeac12edd6097710e1be8870df04386fadc0ebe2de6d4b6f36a7ba1059dc0ebe6e075f56f368db79b4d5c0ebeede6d37731d87650ed25bcda76e075ef6f36a263874adc0ebdae075eb6f36a3650afb5b40de2da06ed1025f68812fbc4097e2204ceb10267688133bda84e6a18049cbf0a3f6d96ead8da12ec6d07d356f4797184e37d8119b67859634779b1a3b44d5496ac22797631e9f6c31f4b61140a5ac2452d611f96b0904b58485d47ba96863bf8ec0b4b7d01dacc200f6573c696afb34b8b126c68ea963474d9aa91a4d54922c227755d1bc18a809b5844e1abe01a5571780ae8decc4099a6204ccd1026688813338c83c858e1c015b0bc51686814409b92204dcb5825d9881373c30092eae4dd15426e8),
      (26, 0x31c24b58e1139c686f362c712b0e218f871214c407c5e203bcb0e1f2839272c930d818e4e469ae3939850b5dc1aa52c98675e4c7036d71a01c0865db90811efe6d157f369264930ebcd1d4de68ea57d5242)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35755 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 4, 0, 5, 5, 5, 2, 1] 3 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x3242b93900f94)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35756 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 4, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35757 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 4, 0, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35758 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 4, 0, 5, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35759 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 3, 0, 0, 4, 0, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0893
