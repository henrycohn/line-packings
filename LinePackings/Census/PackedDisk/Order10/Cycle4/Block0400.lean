module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0400

private def images : List Nat := [
  0x952791a74c44a6ce203a48e01152788ed4404884de03a88c8204024d8a79c02449e469d5140804541e76ce081008f928ed01151988ed4384a6be603a49000910791a754a2a20053721a72004882a6d3bc04542623b50e0118f9892b3400464a224acce8288014dc869e020114879db304e0a23ccc48c0f928913312333502049c4544ca20052821af341020498453cca200527220d78910900ea231c0122046c94714d660450463c4b69813411d104dc612c888344b718134119114d860450453c52618114114f620402466a3be040090a9b4ef7808a908ed4404c3009142a4f0410234d8e59640229e23b51013080349cb8a4136115143ce3049845450f38c50300936392b040c244d4f694440198a74a299004a791a74c4cc20053429f104944644ce48c738a5ec3a88074a08128c0230103090d93cab6388034d1058c0e2326989c6b31002429af8ccc40094c93e293080462a698bcca100926262f9808a788ed44200121e469d52320402498a8bcc40090a935f11100683a4d5a4c40090a6c9f1930803450e58c0c200d1439638b08034d0e58c0e309136957111006731698c8440198a8a5f398910780ea230c81009062a4f3100242a0d93dcc2005342a27138c024d4c8a40e30913541a5020468366b2bc44019cc9ad3111006731734c446011d09a56d1180463a514ac40332645c52f68912880ea2394264a203a48e30804522717b4460118e8cd2b68952880e9239937100911a0b945840244672d8022a223bd129c54403cc2434c0122046c94f3008c8892f54840232267a5734cd84044c253cc012a446bd310004a791a74c41161009119cb0008a788ed4426e30091531231008e99a295b40e30091531238c94403cc243444019cc5a6711100662a698bcc0122446bd51100ce8916964a0e3009353123100ce991696450254a203b08e80912780ea23202549e03a48c820402498a79cc2011488be4d6100242a1279c44019cc82e698cd840244672c460118e8a66b00950780e923000121e469d51028402418979c460114c7c669118045324f8a40810090629e7100cc8912f54840332644c54f11804531f28a402441e03a88c1008a819f2624460114c849e9,
  0x11c234d4c8a40489853521cd2020244d8a79d020114f9c4ed]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16000 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 0, 3, 0, 4, 5, 5, 4, 1, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0xd3d841a7b0cb2f78949c3c2bb0ce5761a4a9298949c3b2798de4f31d0445dc9411cc2798dc4d1fc46e5028dca0622adf82e38689547791ea27248ff2455d048f51d9157780d3a3e05c57c2f94b90f2b40be52840cd0c140168dcb7b1b96ee3ec56454d6f0a8f181eb3ec3d67d4769430b5de916b5181a74845ad4681715e0be52c39cc142f9498e730f040206372df46e5bc81715d13921e341604640d88c4a920ca0c82e3a605adb08b5b51151f5a222a7c4454f088aa20cb84629a5c0445db89c90a1392122723a84aba009573f0cbbc622300440548869d1b0f97f01c6a9c34f60865a8802e34217cadc2b8d40171a009654e12caa0221a283c28706635c0cc6c81407182025503837e05c690060890040a8),
      (43, 0x504728aec379a1bf735a872684084cc82b8c490b14ce82504714aec36996c47189a541a7b2434f6516520631a1024d21b09e6361805fb16b8522d7074be9bf8b5c2e1b97324f31c8c0316888aa011143e222a8c445528a673b14ce74222ee0a08e71411c82fa7005761c4aec39976e1b2d19261a74703e5fd9522f8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16001 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 0, 3, 0, 4, 5, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16002 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 4, 5, 5, 4, 1, 0, 3, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16003 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 3, 0, 4, 5, 5, 4, 1, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x495704594838c684413486d2ca29c6017f05339e25d1d028239e5047251c60817d37e4526fc5761c8aec3a1c6a392d193a8930412b5109c6a3c4953be5f4ded20c1ca4183c4718165762151a478965ef931b8aa8a4fb4aec3415d86a44a12a86aeace351e965d5642a07e504734a08e39347f222adfa2e386cfcd221f9a43248ff4455d08fcd2091577941342605c5802f94c10f2b50be52a80cc4c140171156f13f34803ec568f83969e84ef3c00ec272440682c10c81b21895261941a85c74c865c2913921c2724304e4859dc8db1391c8744b944aba10957410cbbd2202a80e64d9071a4138d476196a30de26a9bc4d63789b005c6882f95c0571a90886d60f0ad0d82849b050e0501c807074cd82840040cb),
      (24, 0x4ba21a8e303cbe9be25d4b44495d25f4de538a29a71452452bd0683ad10a7619411cb2bb0e0686fe0d6a1d9a10223320b0312430533a11411c62bb0dc9aae2862695a66a75)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16004 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 3, 0, 4, 5, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16005 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 3, 0, 4, 5, 5, 4, 1, 0, 3, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (64, 0x3b8d18b729196e5242dca6b5b94e0b419a5643efac87e1590fc48a3bbd1c60717d37d451db4893148be9bd2417a9482f5e8e3029628552348f0470e245f1e656261995d6e15797a4adac851479aa28f43589864575b755e5e8ab6b6b429f1a8e19f0be3cb89c68e5516a4aa2d4cd853b9b0a79138d0c272434ee46d09c8e33a19ee7327fc4e4711bce3b379c7a7439f0e8743870538139210a802554eb9b288bd552d750a22f6d20b8f2348f25011247424d0e84bda787c3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16006 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 5, 5, 4, 1, 0, 3, 1] 6 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x172064ae40d2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16007 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 5, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16008 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 5, 5, 4, 1, 0, 3, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (51, 0xba2dbdb05d93708775d0e1ad82f39b44c8b60bcf5e9166ba19dd9e346b5478f6a8f0ed53f8daa7ecae866a678d14d61ea9aa3d3b5946f6aa8d8cf1a11a231934463e688c72d21af1a2365b446c66892fed125dda24bdb3c8e6668f86cb0f21922f33184f4628a92c514bd8606b32c3c4648bc8c613cd8a2a6314532628a70c303658204aae8b705d0e1cbe3b957a45a2e8678)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16009 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 5, 4, 1, 0, 3, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16010 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16011 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 5, 4, 1, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (15, 0xe11f25c23e3384800708f90e11f15c23e3b847c4708ffee11ff9c23feb8c84c71909adf1b01c23d937c634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16012 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 5, 5, 5, 4, 1, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (21, 0x3c8884771354f0234de04693c08d177135cee26addc4d4bb58c77591a4df1b05be4b53a49a97591a6e41b05d24d5ba49aa74935ce72211c831ab7c635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16013 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 4, 5, 5, 5, 4, 1, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (42, 0x1f45ba3e8b727eb106eb2355f43883f56df7fae770030c5ce442be867a7c91b2fa2dcdf45b8bf58827591a8fa1c3dfab6f3fd73c801852e7220df433cbe8b767d16eafd6211ea470be87117eadc0ff5ce9fab6e0f5a097d0cf6f91a2dec4b93d89737b1332f62669f4335be48d87c91aef92359ec4963d4906)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16014 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 5, 5, 5, 4, 1, 0, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16015 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 5, 5, 4, 1, 0, 3, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16016 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 5, 5, 4, 1, 0, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16017 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 5, 4, 1, 0, 3, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16018 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 4, 1, 0, 3, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16019 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 1, 0, 3, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16020 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 3, 1] 6 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0x107034e08069c0830b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16021 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16022 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16023 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16024 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 0, 1, 3, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16025 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16026 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16027 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16028 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16029 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 0, 0, 1, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16030 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 1, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16031 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16032 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16033 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 0, 0, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16034 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 0, 0, 0, 0, 1, 3, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16035 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 0, 0, 1, 3, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16036 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16037 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 0, 0, 0, 1, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16038 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16039 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 1, 0, 0, 0, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0400
