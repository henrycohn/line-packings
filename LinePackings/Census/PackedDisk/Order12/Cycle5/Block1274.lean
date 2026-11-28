module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1274

private def images : List Nat := [
  0x3810aa4833cd8a0004464cc95d5d00015243c456c0c00184e65091bc9480184c95c8fac1481180e8550dbc9445100c95c4fac10610086759136d60a2594c74c09ac0c20184ca5c917c94830810b55cb4cd845008244acf3c68c1180895d4f8d1841181095d0d7d1448100e95ccb6d102041c6120949d94c5101495c4f6c10602844758d36d608b566e30222511895100ca5c517c9060100a9544f6c1061008895d4f3c68c100caa5d0f2b65071016854cb6c902008c4551914cece12ac03410d2be54000824494f3c68c100c895e0d2aeae0088c33913ada0a30048758938d18a100ce44095bc94c1008a440d59d9cc00046650917c94801046651517de480104a650d19d9c87120c55813a2046611d6550119204610110338959d98a0104ca5d513be4830202558934d58e00886759136d60a12012a5d4f3c58412808a5d913cdc401882449d75d60c12900241953cdd62018e34055bc90a010c2551914cece0104aa5d914cdc66115674c09ac0c2100d0448977d14c3008e858556c90a3004ea5c934c58a0114c74c09ac0c200046750934c58a10088858d55cdcc30050758954cd8a1008a448d76d60e011cc550119204600944758d36d608201cc55051bc90601844659d35d60801046759934c68a01282339534c596011c2451913cd560400e954cb2b5021290023ad33c594011824494f3c696008c4549176d60e00142340954cdcc00044650d15cdc8201824494f3c6962004c33913ada0a100c4449d75d60c1180e44095bc94c3080e65091bc9481100a440d59d9cc011424428d3be5630808758938d18a1180c75893ac10a100c4441955cdd63080ea5c934c58a1180e858956c90a500824498f3c6961100a958d56c10e6289674c09ac0c295116834455b8c011810448977d14c1100a448d76d60e11008858d55cdcc008c45498f4c69630810758954cd8a000824414d3be5401046651177c95001048548d78d18e0008a644099b8c212012a5c8f3c54c0104ca5d113bd5263896854095c8c200886759556c112010ce658538d1480114233a934c596a4916834455b8c0b309474c095c0c2008c4551d76c9100309474c095c0c201142341954cdd6011c6121928d1560215493c456c0c012240232913bd562014c75853ac0c801844659135d5d001046759534c5940080a954cf2b5102014233a934c59600082339534c59412808a5c913cd8ea215693c456c0c00080a450cf2b6500104aa5cd14cd8e00044550d14cd8e0008c74c095c0c220142341954cdd60104a658d34d5d0000024488f3c54c00004644095b8c20000a43c456c0c01221720153719941224f2015581996,
  0x1850754899d98a23a0c55813a2046231d6550119204610090b550d3be4a01182448d75d60e1009095d0d3be8a01a02558934d58e610169a5c35d6067100caa6035de46259cc55011920468008695dcb1a6acb4eb1509883008e5090023ad33c59495de8102866115100086855cb1a66c0100c9a5c35d6062315674c09ac0c23004cb4dc92aeb00184eb4c898d18a30810aadc54cecc11810935057de8a30808936055d6ce25156644099b8c21100aa3d076de50500824428d3be565090023a933c5960114e858556c8c8a2896644099b8c2700868558b1a6764515693c456c0c04595493c456c0c000946858954cdcc02894644099b8c295a14434c57a8400104893d478de8c1008a8550d9d9c67008c854cbbc9020008c74ccbac1026080474d478de8800804645477d6481011033893bd18a001c6120928d14c0104674d898de8a01046645497de921200453e476de90100ce8548dbc90a3008e8544dbc90a1008a95ccdac10e100d04488fbd14c1008a448cdada0e10088854cb9d9cc0004674c898d18a01802436055d64e0008e3404dac90a50048a44879d98e50804645077de920080453d076d650010ce65051bc9480104674d498d9940104a64cc9ad9d02018a95c4fac1062018e854cbbc9022019674ccbac10222acc74c09ac0c26100e9a6c33c68a70096854cb6c90202ac2340954cdcc8008e95ccb6d10215240231113bd560184464dc95d6d00100e9a5833c68a0008e854cb6c902100c895d4f8d184a5daf40a4a200d002984858557c8c8009803494f2c51400144750536c0c8000c4650517c9480104eb4d893c68a10106758938d18a509803490f2c6969dab1509883008e018824520d5de4e20186858557c90a20182448d75d60e0104cb4dc95d606100ca658934d5d000082448cd5d60e008c4651517de48512cc74c09ac0c2008867550b6de1201882449cd5d6162300aa46c71a66e010c25498f4c696201d03484dbd10a100d095c8d7d10a3009095c4d7d10a62840242c93cdd41008aa5ccf6c9106100ab4dc71a6b01008a450cf6de500090a230d3ad9d01008895ccd5d60e00904658d35d5d0008c45510f6de50100c8550919d98e71010aa5833ceca0100aa45871a66e000c2550914cd8e0100a64dc71a6b002840241893cdd442996a44457c8c051296644099b8c2a1156644099b8c203a06120949d94c01a0e23053bd14801154644099b8c203082349cb4d616b2994444457c8c002994444457c8c0010cca5c517c9482014e858556c8c8]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50960 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50961 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50962 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 1, 0, 0, 0, 5, 2, 0, 1] 7 78 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x1dbd001da5001cab001b3f01170c0116c901149201135d001dbc001da4001ca8001b3e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50963 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 5, 2, 0, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50964 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 5, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50965 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50966 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x3f88902788b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50967 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (44, 0x20b7531eb9a41eb9a11eb9a21eb9a01a3a841f1af01eb9a31d92ad05bd3e1c4cc60996f11b16f21781431a376b199aec1812b1178142163d3f15cdc10cdf9f0b6ef914052d0cdf980b6faf13376b12d07c11c5e21046fa0f04000e0b1105b0ec05ce4f0d008e0cdf9c0b6cc10a0459098b0f08808d07802a058d51060d52059d6a048002)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50968 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0x338b12321227318633300619251a002b9c892b9cab2b9ca12b9c7c2f12552b9c852b9ca82e8b0f2dce932db1e62c45eb2529062bafac2a2fad29a7f4284aa928270624807a2685f527078226861a253c1124808f23130c22933e23074622876e21800b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50969 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50970 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x3898df321250318635370dfa3692503506353412512318df229251)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50971 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50972 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50973 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (18, 0x4117a315cdc740914a3f840740b9a33f84060632c3064f2f3e5fe63d8d083c75bd3b0336399ca83a8361399da4398d58060d5e061dbd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50974 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (53, 0x56c0255c5d625447285b4d785b4d8751c7275b4db75b4dc45a199d59196358e98057930759196c59197559196f58d3ea57923856c02e55f24554460653629352e4ee51c72b50998950999750999b50998f484b4c1632ad4fcd934fcdc34e999e4dcaf2473be94c45eb3d9c853c120949134b4b83c74a036b4918e14853e13d9d9e3c1239476403161db03a85594603ca45e91545e4024464ef43c5f64246bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50975 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50976 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x5e16895b4dc26398de5e16a76245c24fce1361924f60124d5f005e5e0ad615cdc25dc5c2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50977 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50978 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0x753c0477ce1473d38b760782760da2753c05728e1c753c07753c0674cf4673d38f728f5771e98171e9806f46ab70dd676c54e96c54d16f46fa69539c6f46e16ed38b6df5916c54bc6b036b6ad05c6953dd68e3b1678aac66df90160d466583d46582e1640df7640df8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50979 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x7c076e7b05a07a8d9479468179467b788741)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50980 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50981 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50982 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x1e91481e914b1e91461e91491e91431a117d1e91471e914a1e9144198c451c59951c512981494c4117a415cdbf0b5f274091490b5f287f045180df9f40b9a212d05712d05c7f04520e0aeb0631f6064e9c1780ae0b59e53d8d010b59e914045c3b033b399ca17e83b4078002399da3398d57060d54061d9a7d0031)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50983 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50984 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (79, 0xa0be988997888997898997a48997a58997739f949c9f92779e46019dc9c99cc5e389982c9befa54f9d9a4f9d6e4f9d9f4f9da54f9da34f9d9c4f9d994f9d6c4f9d9e4f9da49a8d5196eccf99f2099873869769549753e14fb1f64fb1304fb2464fb2524fb24c96ecd1955adb94bd4c4b833b4b833e85811b4fb1e63d9c7c911458934cc692ad6b928f574b82cf4b82e18e83a9935129929af78373863d9d9c9116c490d9958f6ccf161d6e8e83ac8e83a68d84048c84518205518b046e4f8d544f8d594f8d574f8d534f8d588a62908a6293898b784f90d6888aeb87dd6186599085808f84114883610582046e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50985 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50986 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (51, 0x5c5d615c5d63a755415b4d7e5b4d8f5b4d945b4dbf5b4dc55a1a79ab64e158e981aa2744a54a7fa55040ab64e658d3ebaa3bf1a9e290a877b6a753eb53629052e4e651d040a4e4eca6cb13a563eba4e4f14fce9c1632464fcee199dadb94bc1a4fce933d9c8991191292a76c4b83d24b83d4929971a3f2093d9d9f911971957209161d9fa205704603cb45e91b45e4054464f1a1640551e3eb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50987 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0x4117a515cdc540914bae855140b9a4ad849c0632523e5f943d8d0b91763b3b033e399cabac048d399da5398d59060d59061da5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50988 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50989 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xb0f7b6aff24587dd6384114b8b0551)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50990 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 8 254 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0xbd46aebd46bd9dca6ebce3eb9dc9eebce904bcc72bbcd040bbc5e3b94a60bacf46b94a6db94a6eb94a62b1f6eeb8c601b6d3ebb8c600b6d3eab73e98b6d541b53a848f5a8645d38fb28370b5117d8f5a82b4caeb841146b303acb28404b1bbe7b1bbec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50991 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50992 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (47, 0xce12658997a3899772ce127589982bcd1afa4f9dbd4f9db04f9dbb4f9dad4f9dbc4f9dafcc8ac5cbe403cbe917ca45f24fb2c34fb2adc9a7ecc84af2c827a94b833685811cc70912c60235c6032dc50407c4849a4f8d5e4f8d5c4f8d5dc2402ec3c028898b774f90e3c2402586598f858090836104c1013b1a115ec0494915cdb7bf4b4ebecb4c2180017d0030)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50993 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x51ca705b4dc7d1196d51ca7f4fcf2f164d93c9999694bc02c603add083cacf4b1315cdc4064dc3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50994 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50995 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0xcf1999cf199bcf27efd79998d79975cd1915bacf45d675bbd5c606d5c605d5c72845d38dd48363d37245d3724387dd62d2049c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50996 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50997 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50998 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (42, 0xe9bd2ae396f6e72706e88de4e73be9e60de8e5bc1ae5bd4ce45990e1982ce38b12e2199de21a79e197732b8cee2b8d0b2b8d012b8ced2b8d08db5f93dd4d7edb5f94e059e5db5fe5dd4d78db5fe6dfdf9c2a1044de88dddb5b84dd4d86db5b85dc5af2dc59cd2dbd2adb5d3fda54d1d9807ad8f21466df93160cee24811b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50999 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0xe74aa9693c02693c1af95adbf2cd86f85d65f74d86f2cdc1f2cd92f1dd67f6996df2cdc7f54a70f49a79f2cdc5f2cd94f2cdbff2cd8ff3d541f2cd7ef1dd63f1dd61f04d2def5d63ef5d6266db85ef5d65ee77a3ed5b85ec75d4da54e992f63b66df94160d0b65833eeb03caea83cb)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1274
