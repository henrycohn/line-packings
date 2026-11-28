module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0121

private def images : List Nat := [
  0x30808740ab9b0061308a4be705100c120ef9c1ed91e29590020100a120ed8b840311d06cd6910086541b37a440219105cdaf3498e008aa8a452520062b62e0288c119309bdc021a506ac690184c229317c846021522be2c11810448ad7a8c013a134acad1100a448ef6c14020a506bce9638d3010698a80e810c29a1ab008c4732334ad44048483bdb00100a120ef6c040329128bcad22a4063a0919d40209927c4e993e2d508c0224025188e6cd3100082541af3a440322127b4ab008c4649f14ad02540062b66e7c9238b14401880540464ba6d7cda78a5640080f69e29590020008a1192e8b4c01208c5ce2f0114263a1349c02019502b5e903d238b144018001188a4c5ed50910010ee9b5f269e295900201046531338bd3158e6e6100650804448f17b5f148e6c5100601046549317b5cc340041a66a7c5a79a56400800120043b1eb0104a339319b4405188e6cd3130202231f34ac02219105cdaf0104c549313bc80828464ba6d1200a848ef2b404129923c52e0118271a505a4c0238485c9b171990008aa9a4c01388c5cd31011c262a513a4403208a6c9f100086121706bc02311107cdab10088339b35c4045018e8246700046231714bc06638022aa2900948018ad8b80e019902ac6950912010ee8b542430043c26f23a006291338d42031123c4af01844839335b480628483be7001a04129337b406111d24c56d409d0010ec9ac02510d04cdaf00886521b27c4043304a4c5f2008c4821f26ac02412069b96d2014c119309bc0e030d01aca80104c339335c000110ce4c56d8bd239b144018041190a8c9ed001237b14401804120cc7ca2b7a6239b14401846030885c26f100c463a135a5402099283ce91100a321f06cc40321d0934ab008c464a0f4ac44020ce6cd7100886522706bc02311c8941ab0090481a4e5b480730c28a24b2314093a0919c061110e8cd6d01046532714bc8c7026a444e30104a331f14cc00110cc7c52b000076a5640080000d2c510060184463a135a4402190a8c9ed20046522706bc02311cc9452b008c443a335b440220cc7ca2b01844722506acc2039049aa2d1100861a6e5c4041198a849e9010c242a327b5020115074da7,
  0x88684d2b6bc80540483b66e2018e3406b9204a920062b62e0114c119309bccc9b8022aa2901186121727c58403a6958cf124dc06291138dc6830041a66a0090a010ee8b4040398958cf18008e3486b6a1c40418958cf3031c02291138c40321522be2c10088848ed5b840222133b56e1220e018ab9b0cc201d092c69019cc010698a80c508907cd270104e64d693c480608d07cd6950988018af9c004131d33a57020186121727c4c0240485b5f3100ca231f14cc02410ce8cd6d00142239b149c803304a4c5f2611c09a91138c047018a444e361a6e008aa8a48c02a5179c6910106231738bc02219109adaf40a0e018ab9b18674c041a62a1008a3222f6ccc01408e6ad33100c8229af8cc001188e6ad31008c444a2f6ac40220d07b573000c2231f14ac040299179c69041c430a686ac001288c79d316004a23a274cc40419449b22f008c48224f6ac0c0388958cf10104c33a295cd44040483b66e]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4840 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 0] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4841 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4842 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4843 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4844 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 2, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4845 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4846 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4847 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 1, 0, 1, 0, 0, 2, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0x503500406a80430e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4848 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 1, 0, 0, 2, 2, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4849 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 2, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4850 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (8, 0xa13a01327402206a83c9cf0697ec0a273c10295018bf6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4851 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x580d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4852 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x3784706308c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4853 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0x1793901f2be03e5838b09cc1597da2875944cdbd895a2e11345c2175943e15f077115)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4854 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (9, 0xf87c31e812a3a034872d600d9ac808848834142c660458c0234)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4855 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x110a8b230faa4409108584e10422d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4856 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4857 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (13, 0x15d4a52a3536546a7ca461e944c3c143acc266ddc4cdbc13db8410ba6e4dcbfc96d5d12730e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4858 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4859 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 1, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (58, 0x106b5c13cfbe279f8457a8749e5a213cb494717c094a87d225f9238be64717b893aeb522537a38be246928e8a4db1149ba13c2f04497ae892f69125e8224bd310ba647dbc110d528215a9e42b476835a3442e9aa01a483fd4a27d26e8ec4e01ef4723c13407629e8e99999cb31438e53c6ec940d997e96c3a510ba18600b60d703a1a65d73005ca6791d4c9687180b3331c788602cf0bd1f696c7d02d8f805d6820b63e1166b6a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4860 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4861 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (44, 0x5329aec04a6d7c3d993cfbb27967e9e28648c3e6af41112785d2461f3d4949ba807d15dacd0a01f48e394cabb17a5ce514b7c3d168d112c9e3a500f96a01f4d6397e2bb17b566212ab81b5403e62a566a500f9ca60de4b63e529293951453ca01ed1403e52807d04f03329c5ae88c3eb8a1d674dace699c2552ed0010b09d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4862 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4863 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 1, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (35, 0xef59e1d9035bac2df70a900e8a709cb1e1398278718a46e15205c2a41b759fb72c748e31489c2a42379e476eb400da5a1d9b5bab3639b6c491cd71729a11f3351b8769646cd2ccd59b5b530c2226847bace6de59b1c2b2aec16447bac7cc39882a7b0c502)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4864 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (25, 0x4001121f0f7c3e1ec1fca4b3f00961f0f82fc02507c3de0f87ae7d1f663e1eedf47dd3e9b7c1f0f7e3e1ef5f2b360f87b11f0f5ef6c3cded87abd019979b4103e1f087c3e03c4222)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4865 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4866 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4867 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (13, 0x4214882a38f85472020c5f08acbd4143a6e4f6ddc4cdc213db7810bacd04cbfe06e2b9d3337)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4868 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4869 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (34, 0x256b364887af910f63296df2443dec887bf93180f252b8a443e7085d64905d4486a92ccf24747a39b8f56ea8359cc42eb3c72bae3fd4ab1b437e28874c473348c686911ccd62c5714511998a0ba674ccda27a28c4733785da1d0e91d61ba1242ed0d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4870 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4871 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (10, 0x210a4ecbdd342a3c065130d050e9c099b7f10ba712dcca0a95009d3335)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4872 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4873 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (58, 0x106b5b93cfb7279f733eb31c9e59c13cb3ea154a694a8964c621ceea01a154aa93aeba4c86fd01c5746928c835b5a7d2e913c2e79ed49d3b780e7b525cedc8010ba6730bcd10d5274e64039cc7dc835a3042e9b4dea253fd4a71b310e28a571bb47e8d980f3543a4e999a44f43438e5386ec94665a1216c3a310ba1a600b68d70361a65d23005ce6791da61820180b3834d98e602cf8bd1f716c7ce2d8f7a266df0b63df966b75)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4874 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4875 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4876 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x5283a3a460810e91da8d94e512d0e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4877 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (37, 0x59567eb2acfb607436d103659c2dab03a6763bcd2c0e9a581d64b2dd456371f2c0e9b581d38b03acf60759a40b3f48167dae2dad5791d8cf24057db66a46067579202a923b5716b72f48075bc946b199455e475902cd9549238b31cdd4f2ffa8a93b5152229c61a530bd4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4878 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4879 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 7 94 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (14, 0x2b8b46180fb7301f73296dfeb8b3996c7af2d8f63296e10c0dbb981b78b797c36c251ad6e9c5add37)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0121
