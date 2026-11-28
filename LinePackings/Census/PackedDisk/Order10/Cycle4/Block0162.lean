module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0162

private def images : List Nat := [
  0x941a0120af3a880541cc44ce3010d250a086bd4c14080419f379da99c4aa10040540c8649e5230099b84682c062490262a2f230119a8c243d42618048ba6993d478b1020104a410068bdb350a46011ec8a404331428224f12904019f06cd5213080419d11214f3018484c48540c0611d33020a121d269440438d0549a520188129d389c04345427224d008937194c8a4062410262a4f23011928c243c04349427220d201516490f38de76aa322a0402014e6491138d636c1332bcc07c9a0340ab1a54c1388041a13936035b906010041458a3224f201903395348c697466c5980434104009aa7c802438d0934ab94520230677a9d34808c19e2a0119033a691add2608045a4f10118812a713be06608044aa4f84da0120af3a9127804a2c4ec80946011ec9a46b8266e69804049e4545a71a412789103b4ab03a6a2320919cc024e0e5312364a22011693bc0e991915a4671c5899b94401992888044a8ef61dea8c8a8102276a9f22a04014160338a99b2034b24f2acc088d6e4ccad30048710066ae71331c4009688498023e50428e3018536110a7c58023a50428e312204019ed5cd8e988045a4f1121e0228f19b22a13080419d312a20230f34b84e418046aa1203a623412b2b64a13080419d179daa940a810048710065b27101daa7c0a81004e990065b131141c40196c4cde34b2512acc079da98c8aa10050418046a9f248d6e8ccad3018e988044a8f188d2c7ccab300034b1f12acc000d6e4c4ad300076a5f02a840849a0338ab1a4d0728406113310092429cc89c0a13880419b1041a0338ab1a44034e08639650115030a487b448518047b233300928394c48cd0720406115212204019ae5ce6d80d6e4180433a04009686c804620468ba6b100d2521d069440349106396534244009686bc024308a849e70284c201067444024e08629e7008d2511cc8a5840266e11a0b0114e30a488340c238c25221333982011698c9634ba713b080339820112a8c9634b6713b88033982011699c58a14080419f3339820112a9c5d033080409536284e2010684d634c1b33b88058d2f6ccf020080645523392393da0340ab1a4068308e4496388dec4ccea2000c240c2521f3,
  0x12140230f19ba70138c05118912980238f34c00a889123bcad339820112a941237ce2c5100648df19314401848780d22b5709b8096104a89c02811526bce901a0474dab1a650320406114f12904019ae9c6274be4c59002009ca2321349d238ae6e6100613906011aa945d00258412a6788de99b14401806608044aa2f0404e30144624064004a2be2c030c40096883c037a62c510060094e232513a4023308e84d692314600a287cc4a618048b93301246121f06ac04708d04cd6d011c811a705b40e240c05090d019c20116c4c40e0258412a27010516291279c04789123b570011c23412b6c800328406112f000ea6bc6920004988ce4adb07c811510cc48e5003d4433123201e2448ed5c00003d4433123201461222f6cc80518487c1b340946011ec8cdf169e6a4080420146122327b402418046a9f193da78a9020126f69e2a4080400946011ec8a480620468ba6b03da78a902010001308a441e7000c81018453c12230c2521d179daa9c4a81008054dcc444e389dec4ccaa1000434d42821af]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6480 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 0, 2, 0, 2, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0x416b80cac801059c82acc604166e069610091f48123f00247d6020198001730002ff)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6481 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 0, 2, 0, 2, 3, 2, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (21, 0x68ed20f2f4c1c66e41918d82a5d00c40d01881a83479602a5cf0c40ce1881a42cbfe03ab230a599014b3241d59203ab2509233611a4c01d5b903ab74)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6482 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 2, 0, 2, 3, 2, 1, 0] 5 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6483 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 4, 0, 2, 0, 2, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6484 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 0, 2, 0, 2, 3, 2, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (9, 0x801d81003a8200758400ec88022010043c200884400ed080223)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6485 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 5, 4, 0, 2, 0, 2, 3, 2, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6486 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 5, 4, 0, 2, 0, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6487 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 0, 2, 0, 2, 3, 2, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6488 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 7, 4, 0, 2, 0, 2, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (38, 0x82cf2904e6f20baf84146047f26d0fe4d91e0f4e3513d0402770ab3051e28d83a14bc402818ab30f1b8f14371d346a52b8e66d0189810373f786e7538d4ad619d3da3130185e3c90b50cb17a1da2d4330559820ab30d1417e626270c48f00888a601417d626271c48e3f088af7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6489 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 7, 4, 0, 2, 0, 2, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (42, 0x98b6d108fc521371433a7bc6261d1316db211f8c426e2c674f88c4c452630a2423f3c84dcf139f7a1898844c5ba894a531316eb25294e4c62e894a5412337b2466f846cdb48a4cf0989a21313482829cc505390a0a651417ea2626ec48f1b108b4b1417e82626f048f01108b4c1417d82626f848e3f908b6c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6490 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 7, 4, 0, 2, 0, 2, 3, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x350d406a1a7ce20028797ab3087a86a1a29081e40804ec3362bc8318f1063019a869c350d3a6a1a79021d78dc66340801e5b8258c21ea96e08f3362cc5b8364fee6b9316d52b87c24c5b8884a2515712d2466fa371bb4fa07616e0753087405b81c46e3c68dc74f3d259a5e5a20bcb448dc7aa3d0bcc610e74402769796802e80945b81a8827301e17d7262db2570ea884a2595712229e6fc50ca38a194b1dc3103a34fc7347ecd434a1a86933880e41a3cdcc21e89bd43f07470e6c67b8d43421a00d6100a0066c5746e4f319008d1d39a6620924b70380dcfe11b9d523a434cbcb411796831ba8de3a1524c21ce0805012f2cea5d05f8b70349050b92c1dc24c6128ae1d31094562ae24253cdf4a1945943293),
      (14, 0x11c9201a86b1460dee8c1bd9142baa243af3a3bb074776c3476e1843d243c1580e89c4e8ed09d1da4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6491 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 7, 4, 0, 2, 0, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6492 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 7, 4, 0, 2, 0, 2, 3, 2, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (85, 0x1d1de33a3bd2a82df43476d83a28650b5b6a16b79720818797aa07463c6c66dc6e330ade8ff585596b470b448f1caca94c262dccb0b38d5ee57a597375630b44c5ba0b77af2aaa021b8dd67a83081d58d83ab1c3a3510746a31505bc868f360747226c67c8d8cfaa408dc53a5ee4c62cd4b67f0469331b93c83a72341d5b303ab680744ee6f6dc0de7d628dd21509e30746a34e8ef5a7cb2a4e1224165ff41d18e83a3213633709411785e3402663314d284e0e8c7d32d3b1316ec4cc754965ce498b768fe3f1178e2c3f90107f2ad84919d07471e0e8e68d8cf9a50d5349250c6c67d92046f1318c31fc7d82f31187f2010fe55a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6493 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 7, 4, 0, 2, 0, 2, 3, 2, 1, 0] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6494 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 4, 0, 2, 0, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6495 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 8, 4, 0, 2, 0, 2, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (25, 0x320799640f3acb075d8b2f1b1c2e362cba65e5b50bcb70b207976385c4c59744bcb681796dd5ed436bda871852c7aede365dbc04bb780581590b02b6b5fcdb2bda95976e3faedc7e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6496 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 7, 8, 4, 0, 2, 0, 2, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x7dc754dd8c6cb6953b16cc82da556f8978d8e59abd96cb2f2d545e5a9cbcb559796a82f2d525e5af8bcb5d9796bf2f2d785e5af46e7ef96d2a5639f6a3751b4bcb4d97969c2f2d2e5b4a81e0d503caa336ab470df9755e9531b60c3f783542f2a811aad1cb7e5d67a54c8d83111e0d533bdcc166b44e4e7e349cfc6360c4169951ad32a39a654434c9d2783478f2a8c5aad1e34c9d378347af2a7fdaad1eb4c9ce78347eef73099ad1439d9d376c64adf977dd571030231c1e0f4ce89769c0cddb9dc4372c7b6dd8f70bd7533023861e28d6e28f21c0cfe381a016834ae399b3daad1f37e5e61ccda2d84381a0d30b3dc4666b458dd8fe5b75cdb610dd6993a2d068a1ace61355a3f69939ad068bd9ee23b35a2f),
      (76, 0x640ebcc81d6d903afb2075c640eba831b1cd43939a8728350e526a1cea0c3c9b20770640edac81dc5903b732076f418c746a1ce0d439cbc1c81783c090545860a8b340a93380c7d8df973cb696240a9302da5aef89745965229e1865783c0afd46f5fa8dfbcaa0280c7e2df9740b6954316cc92da558f8974d8e59b3d96cc2f2d625e5ab8bcb591796af2f2d605e5b14bcb611796c62f2d865e5b106e3c596d2a6639f6c371ea0bcb509796a22da542c81d59903a9b20757640ea8c81d54d43901a871e350e3e6a1c84d439a3fd31277b960583b8dfa8df3bdcaf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6497 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 8, 4, 0, 2, 0, 2, 3, 2, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6498 : ∃ w, groupOk (mkPar 10 4) tab10 300 [8, 4, 0, 2, 0, 2, 3, 2, 1, 0] 8 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6499 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 2, 0, 2, 3, 2, 1, 0] 9 78 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0x38806471046e10039420086)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6500 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 3, 2, 1, 0] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6501 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 3, 2, 0, 2, 3, 2, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6502 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 2, 0, 2, 3, 2, 1, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6503 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 2, 0, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6504 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 2, 0, 2, 3, 2, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6505 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 2, 0, 2, 3, 2, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6506 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 3, 2, 0, 2, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6507 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 2, 3, 2, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6508 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 4, 2, 0, 2, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6509 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 4, 2, 0, 2, 3, 2, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6510 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 4, 2, 0, 2, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6511 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 4, 2, 0, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6512 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 2, 0, 2, 3, 2, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6513 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 4, 2, 0, 2, 3, 2, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6514 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 4, 2, 0, 2, 3, 2, 1, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6515 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 2, 0, 2, 3, 2, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6516 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 4, 2, 0, 2, 3, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (24, 0x9105f920087e3e739c718bc8d23151a761633872c670ff8b30aa3507a228c2a43b2e389e438e28e386a14c452ebe89e68d13c9162252d444add8765d10dcc321584d42b0a7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6517 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 3, 0, 4, 2, 0, 2, 3, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x12d0aaa545964a096792615524c2a64c1c8c930a8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6518 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 4, 2, 0, 2, 3, 2, 1, 0] 4 13 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (10, 0x26ed634ddac59bb589330dce6865f4cccbe98616b2fc2da4c1b9cbf0b5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6519 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 0, 3, 0, 4, 2, 0, 2, 3, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (72, 0x3b8622770ccaf6241dec4a9b218996e2078e6f739cdeeebcb7fb778c18e68fe1cd1f8ba27cb744f7ac86285c0807b912457239e2e04175c082fb81011415072dc3ef868f2e37a8576cb7dcdea165adb45b353996967e6d2cf859a9cdb2189d6267c4d012d572941b0d1f95e78f2ac42e572945ab10aa416abab60ab565e64ab10a954c756a9913d4f341a8e8154fc68a998c6d2ea617ec9a2e2adcc748694fd18c63b70148a7b98edc138a3999f8b8f46bc528b5b91050d0a1159f416cb9fe9954fdd869e690339ccc275a17ce7327)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0162
