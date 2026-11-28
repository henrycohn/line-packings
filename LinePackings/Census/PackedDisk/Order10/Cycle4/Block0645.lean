module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0645

private def images : List Nat := [
  0x8a66e20142334c2011524bdb00100243d6d3c40c200ce441636be7040966012081008a649e731002549af8a4c0121b32be2a038c02315148c40339732a62c610024417379c46011d36452b30804549317b4c0129b32be29610025491079d319b0807184a94542010ce624c2011935a62f8a66c201423380c22a5143ce37c64a20102330002322938d6e0262c201423380233a6b495b0008d09ad256bcc2011504be6d7ce2a20186120460119253e2903e2a201861226f82880408cc1498401a0e5a452510068398932880122706bc1371848541a51308033a135a44a200cc74a299804883cad3aa001224f2b4ea60d31938065960012a4f2b4e962040229d389dc35b25001905710024417369c537180482989341020124c53e2022a4f19da888d336380659444019915cd2f84902011cc51d8022a7119de8628801221279df193080408cb0204022a2f3b446011516bd333004884cad7a846011937c52b0008a8bc676a00a20048741a7045ec2010232c40332712a5ea7ce0a201861222f9288061848130c022a127a446011506cde914d860120853c5161804721527808a944e34b05361006441cb145440190e64c51618044494f12880331d38a5e02325138d2b6c64a100ce224c2011514be6d83e4a100cc2244e3008c54a29310024496d7c44e3008c9452b74d860115148cc81008a9c5ed5008c944e34b844019915a5f2008cc945255b8c4009105b66f1100674dab8a5d04080464947130c022a137a444019d36ad316c648100ce229402323338d2e9bd44008d043444019935a62f008cc8cd255b80233a334956d83e48100cc22a6f820403308a11804549af8a400231f138d2b9808a83ce34b050510067498914a2b301c8230519acc07208c14d6d302082380b9b8c26111004d6e30984440138b0c25110e14d6e30208230528b0c07208a1466c301c822851930c07208a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25800 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 8, 6, 0, 5, 5, 5, 4, 1] 6 30 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (38, 0x130ed0443c9110f20284ed0f179c3c5e60c13d8304f40801f8285010715281c5490714c01c52f0802fc1409103035c0c0d6130ec8443c5110f10284ec0f17943c5e40c13d4304f30801f4285000715341c54c0714cc1c5320803001c53805026c0c0da03036404095)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25801 : ∃ w, groupOk (mkPar 10 4) tab10 300 [8, 6, 0, 5, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25802 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 0, 5, 5, 5, 4, 1] 9 254 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25803 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 5, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25804 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 4, 5, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25805 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 4, 5, 5, 5, 4, 1] 4 13 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (5, 0x5c0731701c45006b1401c450073)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25806 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 4, 5, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25807 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 4, 5, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25808 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 4, 5, 5, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25809 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 0, 4, 5, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (19, 0xa93772c43109cc092a4de09cc0d29480c9cc0c23039c9023a2303848413c1c234c708d21c2344788e11c2350708d51b055067192)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25810 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 0, 3, 0, 0, 4, 5, 5, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (23, 0x10caab413aecfd8df3b41f0c08613c300cedc493021fcf0aa43b41d4c0880370294dc0a43802249023e370284c0884352668c9a0930220cc08851b064cbc0a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25811 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 0, 3, 0, 0, 4, 5, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25812 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 0, 4, 5, 5, 5, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (23, 0x10c9f2433abd298612c431529862432e352985b4a61750cff0294810a51f72303a48c0e838021c9023b230389209aa3525cd1973a465cf11973b1b061114504)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25813 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 3, 0, 0, 4, 5, 5, 5, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (6, 0x4e02ed0cb14433cfc789061e241d34846)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25814 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 4, 5, 5, 5, 4, 1] 5 3 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (1, 0x1440e5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25815 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 4, 5, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25816 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 4, 5, 5, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (23, 0x15c19457064d5c1925706115c1835706155c15457054d5c1554d0f31348185706455c1825705495c181570545343ce4d20695c03f4d0e7d50548520381480ea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25817 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 5, 5, 5, 4, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25818 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 4, 5, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25819 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 4, 5, 5, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25820 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 2, 0, 4, 5, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25821 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 0, 4, 5, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25822 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 5, 5, 5, 4, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25823 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 4, 5, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25824 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 4, 5, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25825 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 5, 5, 5, 4, 1] 4 12 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25826 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 5, 5, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25827 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 4, 0, 4, 5, 5, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (6, 0x590321640ca59021d640cc590225640d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25828 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 4, 0, 4, 5, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (10, 0x5b01a96c2a65b0ac16c23a5b0a9d6c2b15b08ed6c2b55b08f96c2a9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25829 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 4, 0, 4, 5, 5, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25830 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 0, 0, 4, 0, 4, 5, 5, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (47, 0x10caad7e34b4b05537c0395e0c4a2c439dbc92b783125e8d267a349dd081a6f2364f0bfa783121e0c47773279dcca23c2a65e10ee773258f09d4742061d08466402f1bc99872c66dc40ea6402c5bc9716ac715b45486ac711a71c766c6497c0ba5f02ece00d1240aa5900b06318d58466b6119ed846796119e86c1945f02dd74073)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25831 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 0, 0, 4, 0, 4, 5, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25832 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 4, 0, 4, 5, 5, 5, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25833 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 4, 0, 4, 5, 5, 5, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (64, 0x9e2062783cc9c0556701539c0552701859c060e701849c064a701939c06526ca0098254a009fe8239fe449079613fa58505961411380af940289380b78e235e388d98e236200b74802dce00b768e235a0892c91241a00b72802dc600b7588620e218828862124c8d5932352448e1801c420070f801c463868b885b7e216de885b82089728d5cee3573c8d5cea089738a30c628c29885b72089998722161c8838568260899a8019ea006798019ee0066b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25834 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 0, 4, 5, 5, 5, 4, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25835 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 0, 4, 5, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25836 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 4, 0, 4, 5, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25837 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 4, 0, 4, 5, 5, 5, 4, 1] 5 27 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25838 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (76, 0x2c7380b10e4c23f6ef6a26bda7c9b50b3b2054705840b2054b409f5c22dcb05883c723573e9bbbda8eaf6a17b67326d9d7bb56ca2c8155b2054ec8154c814bb35460aecc26c803faecd2f2f318240a9b2052dc813718c96aa726a71c8d3612dd584b71612dc86c155a3c7128006b2c678cb0e68c21e26ea991b8a4c7152c0b20607056d2b2060afd774c21c43056dfbf5ceef6a38baa68ae2917b6733ad9d7db56cd6c8185b2060ec8184b1cc26bb34d2401aab44f8ab159ea06c1a726ae9c9aa612dd984b73612dd2943cca3c71680071)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25839 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (39, 0x10c9f4433ac0b1ce12c439b08fddbda462f69146d42edd03cec22dd10cb8fbda466f691abda45db5cce433fc76a0d0da8345d03ccc8150360979d7c781c40e0c814ff35463b1cd35d039fd4cc60e00c8240a9f2053e631b074868b611c458470f611c406c1854513f974071)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0645
