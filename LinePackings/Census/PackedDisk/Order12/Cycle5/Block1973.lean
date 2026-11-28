module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1973

private def images : List Nat := [
  0x40af453e40232271208035e5073154120803515283996011023514c74257202caa4582449e764d44046ce3091400984540c8a59d353c4891017a40cc6454405a8e309121288034692439961288034d94441d6659440468e30912138c024ed042994140c0255d2429967188014ed04299481880155d2429960304ab48c475111b8880351488399355004620579b8d055048910176c0ce5088035e88839935088035988941d55010235e847424d010c24598a941d53384025616629120304672896ac11202804620549b8d0bc0d2a100d7a04aab8d0910176a04a8a98404ec8119d58b14405e8e3091290a8853ee0232276394404ed030914740d2a10176a04aa2804620569b8d05484881015b38cc4b98404ed030954a984025a0e629129280462054b38d0b88c02490a63a158a98405e88119d353e57a80876c10293d54b09078b0809b144046ce30914700c2456c454a0d700c245e045524d13a96980cb4c584141d6a80cb4cd84b5148145923008e102067224465aab808c0256c8531d38184025e4e62914b31440468e30912018402560e62912031440468e30912128c02510c74257010c245dd49360b302925bed048da565880355c244a0b010d0ba853ab50f6508034ec2441cb010d0aa8569b50f9d88035582441cb3404025e4e629143480255a08a308e7548014ec642991348402511073156a3e57580cd1a60485404648ceb284885c80155c642993120c025e4a63a1595c48810155b8cca5c48810125b8cc50880356d283989b01023368e84965a4848810175b8cc83804648d5b28489b28a146e0321e51200684955b388cb3ab032e60121a57d0489100bbc0cc8d848a100d5c8cebc8488100bab8ccb50489100d5c0ceb5048810125b8ccbd0489100d5c0ce75cd09100da204a85cd2a100d7a04a94004650ceb28489d98a155c830090754d0910176a04ab561232dc81008c009c682892ad9891010693d50b55a50104a938d4bc10d8a80462055bb8d27d048910175c0cc7d848910145c0ccb280462053ab8d0bc848810155b8ccbd048810125b8cc626d3880877d14272595980878d942b0184726668556305cd27a84d2c51498184546e2451e798184546c2451e75580462053ab8d05300472055bc0d234002459d2a288c1200685152b388c74080156c64299355004620569b8d05300472056ac0d2530048204ebc8d4558047204cac0d2b518a14dc830090201d092586a5d630104aa40ccb490f5440462055b38d253c4891015b40cc53c4891014b40cc5440462055bb8d2a3c48910175c0ccb3c48910145c0ccb44046204aab8d25440462056ab8d254448a10166c8ce,
  0xbd4488100b9b8cc7a84891017a40cc6188015e5472150409c605612511967190205616611527098604ed041154b09860468e411523304025a147a912128c025a134b1d59190205e8e61151998801598e821546188015e8e821523384024910b3154702cc2266612a91809c6056c8511934194205e50711948190205e4e611547dc489100bac0cc998801399682154898801519672152589c6056124119672596980878d14253e92b80834c5865ba75b0d202322793d54b80834c58653e55b80834c5868190205e546114f95c488100bab8cc5500462053b38d0809c604ed451189550489100dbc0ce04dc4608cbada085544881013b38cc058467288dac112054488100b9b8cc5098404692419d63304025a0ea291255804620549b8d07198404ed040954ad8488100b9b8cc]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78920 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 4, 0, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0x8b6fa05b8b9071aaa01b70105b8b701b70008b6f905b8b5071aa701b6ff061d4f004110004121061d4a00410e05b81d041bbe031e0e02b80601b6fe004122)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78921 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 4, 0, 8, 6, 3, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x32f0b125cc4b3151f124f301233c4424f3022145693051f03051ef233c2b3051f12145672f1aa32e40b91e1dcf2e40f91e1e072f1aa12e40b81e1dcd2e40fa1e1e0b2d12da2c3c922b17b62a3c741b17281a50e919602e19603129ce162674f527745c2674f828dc3b26749e27745b2674a125cc4a115e6d24f394233f6622f09221457d115e6c0b7372233f5b22f09121457b20b7f01f1bb21e1e0820b7f41f1bb71e1e0c1da9c91c13871b17291a503b1a50a6195f74195fd018637e17e0fd16cbd515cbd813dbbb0edaac12bd4611545b0b73ad14cbc014cba213db590b73b00b73af0952ff12bd4711545a115eb51157d80b73790b738c10efa40fca180fc9e10ed99e0de22a0cda280b73850b73820b73930a727909530109531f0967a4),
      (79, 0x12bd7614cba448f3bf12bd770fc9e33051f74723f74723f61155720cd83046f8471155710cda063c781e28dc6f25cc6c1a50bf19600329cf483eee8a3af4fa28dc704367f845739d25cc6e3eeecd44e6a943687f42e6a21960010cebf441694a05b821041bc8031e1040401a3ff0f13ee4df0fca580cda4a3d72583c781d3b6c953af25939d6e925cc6a25cc6825cc6614a9ea38139037172b35bec836367435bec92f1d3820b7d31f1b5820b7cf1f1bb12f1d3620b7cd1f1b5720b7d11f1bb62d15ac1da9ad3415051da9af1c13861a4c44195c3d195c3f29ce182674ec336ce62674ee28dc4132f0b00eecbb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78922 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 0, 8, 6, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78923 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 0, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78924 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 3, 0, 4, 0, 8, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (82, 0x20b82b1f1bc74c370c5dca265bead764dc6963cc691da9f21c138f6230d220b8031f1bb020b8051f1bb51da9d21c138561b18b61b0ac61b18954ba7454baad16aa2f15aa324f4477603d0e5fc4a14bb2a64f44764f44cf4bb23d5fc4a04bb2a14f44754f44ce4bb23720b8291f1bbd4c370b5dcb655bec545edc1e5da929572d11572cf8572d14572ce35c13dd5a27ef59c9ee5be9045a27ee59c9ef58e8da5727ed5727ab5727ef5608ad558f0f4db1bc54bab3532d285239a6511671501d63501d664bb0e74f44744bb1274bb1f04eaad14bb2ad4da7ec4bb2c34c30ec4bb1304bb2464bb24c4bb1f64bb2524a02354982cf4982e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78925 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 3, 0, 4, 0, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78926 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 4, 0, 8, 6, 3, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78927 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 4, 0, 8, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (19, 0x29ce371a47261955406e4a02501d646dcaf10edada6a6cd26da7a86c3d476b4af26b27a9336cd16a5adb69bd4c680de5673be9668de46583a9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78928 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 4, 0, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78929 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 0, 8, 6, 3, 0, 4, 1] 8 159 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (66, 0x14cbc17f3d94071aef7e09127d4cc67cad6b7c8f5767270474b10e74b1e86727037ba93974b1e77ab40c071aab682091672706799c7c68145874b1e6781afa77982b7645f2749daf749dbc671687756954749d6c7553e1749d9e749da4749d99738ac5728d5129ce38619d831a4604619d5c1953e9619d7f5a199b59ca6e5be3eb5a199a59ca7e59ca6f5be46e5a199759ca6d574b1371e4034b9db071e9174b9dad4b9dbb4b9dbd4c1d6a0eeccf4b9d6e70f2094b9d9f6f73864b9d9c4b9da34b9d9a4b9da5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78930 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 8, 6, 3, 0, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78931 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78932 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 0, 8, 6, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0x8319998446ae8446bd83199b8327ef82ca6e82c9ee81e3eb81e90480133c80133d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78933 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 5, 0, 8, 6, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78934 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 0, 8, 6, 3, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78935 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 8, 5, 0, 8, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0x924a1b8c149b91925490bbfd90bbf28f92748d16958e92468d16968713078c149c8ba7445c16ed8ac80e893d3d8716858716a788bc008716898688ae8500d9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78936 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 8, 5, 0, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78937 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 8, 5, 0, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78938 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 8, 5, 0, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78939 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 5, 0, 8, 6, 3, 0, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x961b2e80133795999795a7ed949251938de9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78940 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 8, 5, 0, 8, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x29ce3a8c14c7a026c114c9ed9253c59faada9e1d849e1b239e1d8c9d999c83198f8327ab99cae79864029c98e197135882ca6282c9e699cae80eda829b64f19ac9ee99caeb986405971af79719719716c4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78941 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 8, 5, 0, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78942 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 5, 0, 8, 6, 3, 0, 4, 1] 5 22 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (15, 0xa61af983198da4c5f5a591ff82ca61a4c6b89b64efa4c5f6a3130ba31239a28a8fa28a97a28aaca1861ba1861a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78943 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 5, 0, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78944 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 5, 0, 8, 6, 3, 0, 4, 1] 11 2047 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0xa7135ea713618c1710a71340)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78945 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 8, 6, 3, 0, 4, 1] 10 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78946 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 6, 3, 0, 4, 1] 6 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78947 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 1, 0, 4, 8, 6, 3, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78948 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 4, 8, 6, 3, 0, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78949 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 4, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78950 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 4, 8, 6, 3, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78951 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 8, 6, 3, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78952 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 4, 8, 6, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78953 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 8, 6, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78954 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 8, 6, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78955 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 2, 0, 4, 8, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78956 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 2, 0, 4, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78957 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 2, 0, 4, 8, 6, 3, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78958 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 0, 4, 8, 6, 3, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78959 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 4, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1973
