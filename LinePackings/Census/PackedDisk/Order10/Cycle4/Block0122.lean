module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0122

private def images : List Nat := [
  0x3004e84d2b2b400209105b4ef008c4549af4c480508ce6cd311008861a6b8bc8a8024c724672004a331e98cc803304a4c5f2011867424b1a58404d5119de80118254a0f3a480130ce8a57330808835e55cc4603a0b495b20184e64ca98aa045024c724676c5e79a564008ce640022aa6900906231738be4f69e29590020118a120ef9c048740043b26b638d3010698a802419449b22f4ada39c1c401840312127b56910086549af8a440219125b5f113913018ab8b22958e6e610063004483a695b4c0111d38a56d008c8229af8cc402198a93e29100865226d7c4c0209d0935698bda79a564008045020c7246700808335e55c440311d0935691008654a0d7a5845024e82467100864426b6bc045018e8246702890120ed9b80c238d01ae48349cc010698a980219d092c69100ca44a2f2b58404dc938d707100c824e35c984049c938d703498e008aa8a452520062b62e70086941ab1a450720043b26b10088549af3c40e330041a62a80086749ab1a40e618022aa2900086741ab1a450438062ae6c3081072da54cc061388c5a63202050229a77cc440290f89db3100885426d3bc002198e82c69700866424b1a48a9018e8246700946239b34c404119935a62f20150120ed9b8041214f69e333326e008aa8a404530464c26f50910010ee9b400228483b62e7008c3406b9220a2024c724671220e018ab9b18674c041a62a019cc010698a92d58e707100671990008aa9a404309927c52b2020a1192e9b480540464ba6d2014c119309bc0f48e2c5100600948018ad8b80958e2e61006648808396919df269e29590022018a120ef9c1f148e6c51006409d0010ec9adcc340041a66a2014263a1349c0048dec5100612006935657c404119519a5ed40a0e018ab9b14c2024e824674c5639b98401840338885b6714cd638b984019f369e29590020198e008aa8a402438062ae2c03da78a564008045098e84d271008a341ed9a440220ce6ae7100046231698bd502024c724678b5e79a564008001208a69df150048231e78cd8a2024e8246702880831c919c04309cc9452b8bd239b14401880730c28a24b7c5a79a5640080069de9590020104a33a299b4002014c72467,
  0xc0238485b67110088339ab8c848801c69acad61012544677a0ce830041a66a30082821ed5cc40219105b5f2300448392b6c802401c68acad0094041a2d2bc040315119de8000861216d7c4c0111cc8a573100c442a2f6ce02401c69acad0008261a2b4bc0603848595b100044331e95c54020a089b4ef71a00612691ac023288c7c533019c2229b14cc04608c87c173009005122c3be4d83d471a480000825222d3bc041198e5a63212004829e76cc00330041a5ea01802721a55c4001188c5a5f000804429e76c40221a0e4adb212a48018ad8b8024188c5c5f201186121727c5c40418958cf371a0c010699a802428043ba2d0398030a282ac40222123b56e01882821ed5cc04139935a4f120182321f05cd42620062be700104c74ce95c080618485c9f1300901216d7cc403288c7c533008c4531317c806209c89b5710088643a2b6cc40228c88bdb330050239ab4cc023110a8bdb300904331f15cc040299179c69000c2229af4c400208c87b571038c0612291acc0111cc4cd700184c2292f9c004028483b62e0288c119309bc46021522be2c0184c229317c846041122b5ea50082921af3c4023118a7c53351012120ef6c004028483bdb0100c8849ed2ac041194c4c5f200004120ed5b806209c86c173301c2229b14cc404188c5c5f20104c549313bc4802a123bcad0104a648f14b804509869b9313008e121726c4c01388c5cd31011825226f3c4403208a6c9f110088339b35c4003104a4bdb01214081a6d2bc4a601069bcb101844731335c0067104a4c5b22014261a6e4c480609489bcf1008c462a6f4c404128cc7c53300002018ab4b004119915a5f20104853da78c804509109b4ef30044645e95cc40311107b573500824426d3bc06209107b5732300a945e71a404309526bd310088674d2b6c080638d01ae4801142339b34c58403a6958cf1008c45492f6c040222133b56e00082339ab4c40001daa40804000034ada601000008043b12b]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4880 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4881 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (45, 0xdd496190f60321ef8684ef8c02e90c0222321f34601740ba0640805b62959e452b3b8b41661540d6100b7c52b3c09f28a0761e824c5e84794c86b1e4103c901e71802016e0702920d6484100bb03008b0405650bad9c175b5c269ba0402f009a6d815c674269b78402ed0761ec0d71a8141d6021d3503ad1a05c2d006e2f003094)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4882 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 4, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0x15d6a6279f684f2cc0aae3314c9450507445104409e1708283a41740cc400e9c52b3a1003a811e5224cc47840f221003a911e52427ca689592792337f1740ca3f0e84801d09180eb22acec420b5c841721003a32116742e81b47e3e61003a51f8f783c5b28141d7021d3603ad1805c2cc74f238e3095)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4883 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4884 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (55, 0x3f0e78300869b8115210ac8423ee07e3d71c0c3d3712826d30d0300891b4c3c35ad1c100b508ab3e18010c3485a8455a388ab478aa0730805a6455a18b8b3b0402d722acfe4559ec801cf19d29a1540d86374342016d11567d22acfc64c6ccb8b350aa07431ba18100b608ab4383b0f30805c2600440bc1d10402e00805c8180454202b205d6cd2e2d345897482017385d6d62d653658975c2017283b0f5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4885 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4886 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4887 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (16, 0x420fa48040ad04291a01481410a4c8051f4fe4489f0bda3e17c67668ececd4f1eef063c66247668e8e8dc31ca3e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4888 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (24, 0x4207508070093ca582794aa4eb97a9b93a13ae5f1d1b854dca689970fd2eb4b2512a2493462910eb9223eba2a3ee4548068fbe251995022a3ed3a370e728f991395121b31b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4889 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4890 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 10 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x14c4a1a95d34503536a25a5140f01a81a9f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4891 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x70127ea62521cca1bb9949d561f74c15295ca29eb8853c701290df5b95585982b0fb45bad4cbf2bf958597afcabd6ead92ac2cb96eb5b2b0fb234965cb75b25b4669b2eb8856165ac9463d6eb6536569d6b1662b75ae9587d9b547bb561674ac3ee1a4b4eab0b3168286eceb31d5859f2b0b385bad6eac3ee5587dbad31b311e53648c9444794e08f2a06606f2cb8f115859e2b0b33648b94a8c8d89192788f29a11e53e23ca895191a88f2a156167eac3eed8c3d9b1129b61a9ae80284900509a00eb75f8a9ec12bcd0075b2fc5373f918e7f2319585a2ab0fbf5ed75eac2d0176819ae2a1d561692ac2d116eb5c2b0fc2561f7cb4c6d04794e92325011e53cb2c99160156abda4556168cac2d055614eaa3238),
      (2, 0x18894d36569a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4892 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4893 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 5, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (24, 0x7a1282f42519e84a18a56947a128af4250852b4a8a92a214ad2c1c277438566bd888e7a128ef42511e64c6bc2b9c775402eb6ae9d8e603b1cbe75b56ce94229d25f33a4be4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4894 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4895 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4896 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 0, 2, 2, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4897 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 3, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x3fd47f7ee22afb0319f0157be0af5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4898 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 2, 0, 1, 0, 0, 2, 2, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x40708c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4899 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 3, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x20984740f08c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4900 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 3, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0x8c345d176dee2ad1744c9cc88bacb0e2be218eb2c289c88417daf80af9f0583c1b115)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4901 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 0, 3, 2, 0, 1, 0, 0, 2, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (13, 0x4842be90854b210abe3e4e43945428363a11c031a3657c46cb0787054afdc74100a3fc6caf5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4902 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 3, 2, 0, 1, 0, 0, 2, 2, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x2484e648cbed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4903 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 2, 0, 1, 0, 0, 2, 2, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4904 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4905 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 2, 0, 1, 0, 0, 2, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4906 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4907 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0x95814d292bd652157c9b08c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4908 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0x15069149e5a093cb46a517bd4f691e984ca528be4a426de4f0bb68e5eed1cbe3a217bb4368ea80d23cfcbde9e93293a265671a384dd36f2105db35b434845a0ccda4521168d3068ea5c5f1cb4be4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4909 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] 5 30 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (22, 0x2da4efda8097b461ed5f7182ce16e3fd47cafb8bb658f7ec413dd845267fa8fb5f717aba14ea7a3e1ad370d58c8e2b199bd58537aa15e64f0ba2a8156d4b094)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4910 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4911 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0x601a08190f80321f0afe4d00c87d0a217a17cadaaf55d6cfcbdcbc14df7729eaeb999dcf314b8661d6fcbf65c5e9cb4be2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4912 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0x1928f109e59993cb3cc854a34f6922984dd639abac64bae4f0b9717528625a9fa217af878fb70b50fcfcbe0bc17e577270271a394dd3742105e135b438845a260aa1d2116933068ee5c5ed4b4be6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4913 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4914 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0x19a5a34847df108fc28bb6f1176ddc84dc2694c3d37128f11759a18e8668a0743485b10c74cb4178267da9b863a6b0c74de6e9b6672475cd2d71306a7b3392865b2ffc1294b9430f0bc1d296b29e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4915 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4916 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (26, 0x842b29b8116211f7fb02f875c44748cbd4d140e6690b4c8b7521931b42f07499a5b38b594e93cb2f2785c0420bb0845a2eb30b4190f82321f3f5597e09317bd4637c17ba9f4d8cd0170d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4917 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4918 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 1, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (22, 0x14c4a2281c7ce0931aa07201081d4efd974dea9549d72f376d5cee1ab648875977bc1b6d9322272a1420fa68040b5042912014843f91207c2f4f6b75aecf1bf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4919 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (39, 0x1e12247c2447f95a31f1133fe122427e8454fdc579fa109de70fdd28433a4be2ee2dafc9231f9a819b99488728a79c9231b94e332fca86ed5710692cb74053c765c6aebd75ed62d03ab8cef4f4249c66244acdffa19a2f3f31be694328028510075c728502e4918bc6c66b8b97ef0f1bf)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0122
