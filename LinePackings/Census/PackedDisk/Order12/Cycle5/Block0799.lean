module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0799

private def images : List Nat := [
  0x1468c3008e42a5701150408d663a758a46ca5e477a8808a46cacec77a8808a46c9de877a8805100f952c66452361011552c674d23652d15100e30912200d44094e65a719a46e5d6c78b08001191a284e3225761011a2ac674d231009571a0a44aed2005371988552f13ddea9c6856a0403080fa214465a713da747c549610023c6747d949610023da327d1496100230055b3888532331180da4a0475d2b0289165a8893ce33080f92144652f13005583888532d33080d84904552ef1180d44a0475aab1180d9220475aab01853b31c88556530053b3888532911180bac1c465a693080dac10454aef50092408cc742b733a081009562a7734a040090ba35f634a040090b6d1f6100d7a2890731330185774248a34ab342e40090b935f4342e40090b6c9f45a4706dea79b880142e4019cdaad33142e4019cd5d53303ac811a13aacad33262011498d9f45a46ebd6678b080a0092408cc742eb351a0122c57c66a05a8c22a3279c6904a861220fbb4ab349a0122857de2a052c6122517b4ab05a2233aa99acad33ac81009562a7134ae40090ba35f130055b408a63a6984ae201a895b4afac1cbbc8c40090d34ae40090b6d1f11d6775a5d161006059ca23270aa4675090c200d283af51da354cd8f51006b5660239271adb003a1651192aa46781009ab98255a6781a4c20054429f70115583988b4ce3100d642890732b3028923090cb522f8ccea7dea34b080008cc22912a59f10114e30914941b7300579408a63aa98da6d2bd1550806041c811a4cadd6551013b31c6855235090e200d4941b750094408ce84aedade6b1a5d161006b41cbac8c40090d100d7a28907326951011a598674d230285371188a5a27bca8b6c0c81008e009578190ca49e5ba46e5d6678b080b090c200d2839750246e5d6678b080b9011a298674d2305ea2341a9595f204ea46452b19df615a20232a79a56e05e445522d79c6905ea2341692b5f2a1011b298674d23b8092408cc742ab01011a298674d23008d45110e84aed100d79208e62a913c5ea9de856a040819c81009362a971180d942c47552bb32897100a11a136008e3090a942f571a040090b6caf40288fa4ae8834e33005361148a59f102891652e893ce39b2d15100e309141180d442c47526bb2a9161008119d33005161148952ef600903090aa49f7a32d15100e309120185363ac88556501851a32c874d65]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31960 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 5, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (48, 0x133414304fdc81f5d899a081827ea14a5fc7909c8f219c150ba82a174c4d49b099a160638d42226fc76d558d67560a522226685018e340889be0a52e014a5f04cd038c13f90f5cae2e8b10542f307a1c71334260c71ac444e107a1e60f43bc12499018e2f06d3550924c40c7170294bd8492610638be0a863c084db0109b402136a0017dc002fb0005f8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31961 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 5, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31962 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31963 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 5, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (3, 0x4a37e0946fc910df6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31964 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 6, 5, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (93, 0x305d9d5ebb4cbbb4016eec7a455cb48ab9491573522ae6305d9e5ebb4ebbb4196eec72c0a20581446b028995f92da24d7d4dbbc6abe0914eb09a85d824ebbf49d748136250a455d4449aee91574d22aeba455d048aba491575522ae8a6c4a341da768935fd36ef220ed3c53abcaa1760d3aefda75d214d89444a29cc9453a928a74449c668d4e811270321d4c14aef5e7d530512717a3539e449c068752fd22aeb1f54c0449c688d4e6512703a1d4be41da727d52f8f177f1e2efd3a5d5678ba98e97561533fc3a5e1254cfe8e97851c02b038055e5a4118a99fd9d2f0b3805626d349cd5e9a14cd2f328e0e62da8caa7a594cd2c2a9e925f2014981e59303ca2d208a553d28a66959303cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31965 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 6, 5, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x8e5fb31cbf12397e1c09f098b7d991b387caa710154e2389657d1276d8aa71145c21f893b6655387a08edb43170a8575a4553884aa70fc132be813e22fcfaf136e76b3e68d50da8ea173b5c0ec9b74e9e6e9a7cdcc7e1b97c6beb67876abc6ed5799daaf2bb55e4703ad2dd3a7dba69fb731f96e5f1cf7c6fd12793a6dd8279f048d1584d42ef1a24ed84dbcc2a1b52142f30b2ed0063bb4c9d79253aeb42744cf76ac10893c8ddab063b560976ac24ed58391276a3b560d76ac26ed583ddab053b561076ac16ed58453a2683ab5744db9dccf99a1cb69f285cee703866dd3aa1ba6a4b732056c5deed7b4e91279426dd836bda78d1579542ef2224ed94dbcc4cfb51d42f3132ed0663bb4e9d79293aeb4a744d1),
      (92, 0x6e6562dccabdb9958533eba8e9a7d1d3a7a3a772373255a56cf71d34f63a74ec74ee36e64ad41607262e904c5dfa98b9ad3175a262f24cf5d8f98bb7c9d11d9dab0a3b561a76ac2ced5855dab0dbb561776ac30ed58653a23c51b6088e9a931d3aa23a776b73261a0b03731748662efdcc5cd798bad331792a7aec74c5dc14e88f51ccabe39957472dab8e63f11cc956753424731f78e64a888ca9942250a2323d98899f3111d911950a844a044646f31133a6223ac732b19b4bdb1cc81639930a232a750894488c8fa62268cc447a9030231cbe365965a4a2ef7933b27266c9e4ce19c72fcd6e5f891cbf3a397ea372fc38939931cbf4a397e9c49cbd8e5fa304732618a6e4829dd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31966 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 5, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31967 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 5, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31968 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 5, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (69, 0x653ebc207d74dcb6af29f58103eaf6e5b598300bea66bee4725ba99db17f76753ae6b5e8a20a9647b83009aa66c2bb5605a99dbaed5819dab03de8a1fa964858ed5d315b0461a5edc1805b5335fdaf69dd4ced9bfbb3c9d735ef451354b23eb6805f533c9eeb8dfdad81ca9654d73009ea67952455cf48ab9d52caaada016d4cf2841da756b606ea5953d53beba99c0d674e82bddf354ce09b3a73b54efbaa6703d9d399b014e76029cac053a580df8aa77d96037debddf3d68df6aa77e15338cea671b54ce34)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31969 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31970 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31971 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 5, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (92, 0xe0165dc02cbf805986f07abde0f59c02ca780595700b2bde0f4bbc1e9b783d3f10671d41fc5a83f8f507f26a107ed420ffa842037054eee09dada1db3b43b0b507eeea0fded41fbfa841e75083d6a107bdc1531b827576876bed0ec0da1dd1b824ab805a1700b43e01689bc1f23783e4ea0fefd41fe1a83fc750845ea108cd4211bb82a7b704eded0ed8da1d83a8c4e35189cea313ada5a13b4b3f351899ea3134d4626bb4b41f6967ded2d17d4629fa8c543518a8ed2d08d93087ad38eb4e37f6b4e39d45ceba8b9db3953a6a2e71d45ce59c9fcf5174a6a2e95ce54e7a74103426ca684dc5ce34f3a71caf4e393e84dc4ce333ba742ab426cae84dc6ce34f19a65d734ccc669974)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31972 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 8 254 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (30, 0x3783d56f07a4dc146db43b337050f6d0ec7de0f8fb828eb68765728a36e514d5ca28eb88395710700e20dffc419cb883386e078ddc0f13b82c63704746e0af2dc1627b8238b7057671069ddc0f1db82c6770474ee0af3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31973 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 8 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x73859d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31974 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31975 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 5, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31976 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31977 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31978 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31979 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31980 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31981 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31982 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31983 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31984 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31985 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31986 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31987 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31988 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31989 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 7 110 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31990 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31991 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 1, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31992 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31993 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31994 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31995 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31996 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31997 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31998 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31999 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 2, 0, 4, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0799
