module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2253

private def images : List Nat := [
  0x5a6f12a87895a814af0200cb4d5cc03135811c71aef289140acd96408ce60086b284e84914bc9f40090d3c54499140ab1d6408d0b0948200cf6d250a99d0200576c90a048cfadda2444abac0d25bae0121a5322960094f8cd8445a6e12987ac08073276011478d102a5a2c121479b880032a9811d338d779090a81814b308ea5d6e34a034b0807a0526da803416502acf30913895b4ba0506d24033965ba0506caa0339657a04abca86011918900ab32861224f7a04a8d2c6011939900a8b2c61228f9b8d05d6e0121a5900c4a205073156352560090d7c54404a8d309177957034a140090dbbd4465a34011477c902052cd309117957215ab1019cb9a5847a0526d2e0341657a04a952c601191559f2122856c0c05c8d46c2e0121e5b8086a284c74112b890a81812a308e5c0ceacac2011899a98271016a20d0a1140b4592408ce8d9f4011476c9028ddf4011476c90261140acdd6408d00284cac086459d39daae129874c080009487c8c465a91100c49d9488399585aae100893cd8a10086bc90a63a15b11409c594408ce951f60090d3c54495df40090d3c544342f22004e6d10a15112200ca6de0ea4a066d90e2004a14a90200c85ddcc35248200507d94c611409d9d4408d05100e9d982342a9a11408d992408ceb11409b1d4408d0b21427d24c200d0b4a066d10e2004a51010ab1c234ae9742c6610159204a5100c8d2c233a69028547118644ad162a8271016920d09090a30091a598e8d156011834cdc6755961a66022a277d236011434cd865d5d61a66023227149b501a0bba5c49090a81817a308e7a0526da8401a0b3327410091bbd48349b40090fbc54498082bc0d46290f12ad5300919a58e052ed30911795720566d342e3595e889140b5192408ce99140b31d4408d0332341008fbc948341b20090fbd144a2142b4a0c200ce121b201a0bad9c433a6c10091bd148619d020055b490a71a0820055b494c33ab02004dbc90a12250200cbad9cc53276011c34d60655236011834cdc692142ada0c200cebc1c6a490c2004a742a6610179204a12a8c300899d9d062a8271017920d0a2142bca0c200ce0120e129879da88a2a4261017820ce15a13019cbaa58414255019cbba58475994011478c90295a8c121478b880800c49205673154a00869285663910991c0b3155818488080a9190e232977080881a4c22a977d9553c6602312382856300924518ea00866285674112a890a818179308e2d9d15d660331239a98271017a20d091a0e40815b308a60948200d7a4a0e8aa8261017920ce98044b38d042994a80c4820567315289180a595371848b80869285463910,
  0x22a80b31d2408d0610144c6e233a6b22a80b4592408ce610164c68233a6b4d236011835cdc68a982bd10e200d2900c440955839964c676011835d5c65daae34a034b080a0948200d76ca0e8d994011477c9027a142bd24c200d09b1d6011478d102830d61009375148748d40090d859447a142b524c200d08a982b510e200d29998e20055b410aa0948200d7941cc8090a300979518e7d2f2011476c1027deb2011476c102118126bd0a24297300449d5d04299670082ac0d6629123080a7c9102329730044ac1d24299660086a285674112118106a24a23ad5308086c24e22a978cd36011835d5c689140b4d94408ce4da34011877c94261140b4dd4408d04ce36011877d1420120e4d58695d63ab236100933bd486d2360090f3cd4491a0e40817ab08abca066d10e2004a71a12200576d10a83936011879d14263936012035d6465c0ce9d6c2011898a84c9d2c6011c96c8d05d6c2011c974d36011878d1428a84c9de86011c95c0ce9da8201189]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90120 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 7, 8, 4, 0, 4, 0, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90121 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 7, 8, 4, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90122 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 8, 4, 0, 4, 0, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90123 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 9, 8, 4, 0, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xc4e3d01c8471ecab21ea70d1ea7143026ed2fbd8101c8461ec95501c8452e674a2db0392c421123a6f10568b20446c8063d832bd2b30446d22a16771ecaaa2a16761ea707293cea1fdaaf1953ff28125427bbf226aa102553d424199a2427ee19543b23996022e4b116463a21999c2197101da6c21eca11204a021eca7e1da6c01ec9d218aa141fd9a21eca6f1ec9ef1954361da6c11ad3c518aa151c68b11be46e1ae8da19543f18aa131760f21646421146ed15480610c5e11450cb1450ca0d3723133e23133de7133dc012c3cc12c3e90d371c1146ec01ce0f10c5e00fdd120e6fad0d371f0c301e0c30220c30230c301f0c30200c30210bce140ad38b09d38b08f5910754bc063c0405539c0446e10446fa03924f0245c201ce1300c5c2),
      (27, 0x3589e6358aaa38ce342a1ad537a18936b02136b02036b01f3589df358aa332d6261fdae819525334bd1234bd1134bd1032d62433577f19526132d6251fd9c219525f32d62731f7381952630c4e3b0c4e3c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90124 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 9, 8, 4, 0, 4, 0, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x601db301ce1e5f421f5e1f110446ec5db01e5c3e2301ce3301ce0659d3a058d4c15b77af5654c101ce3401ce0759d39958d4be5a6d395654be01ce2f01ce0359d39e58d4c057d5d65654bf531d64531d66531d635516b6541dba541db9541da1541da2541da0531d8c531d87531d884cca7b5234365234264b182f523eae523ea851e28950f4f34f628f4e53e94d74f14cd03f499b1c499b18499b1b4b182e4a9db54a9db74a9e614a9e624a9e63499d7f499d85499d8648b6a14331ed48b04d4116aa4116c94116b8433db541168f433d61476ffd4673ce4538ea425a7f44f04c3b4a563b4a7a4116ca433db1433d5b3e73b4425a314116bf3ae79f403dd23fc3e23fc3a23ad3183e73b53d622d3b4a193ce9963b49e23ad2f9395432395435),
      (70, 0x15232d15232a152325752b3b752b3c752b3d0fdd0674e68c1952557241557241a072416a6fdd0773f5001952576fdd086e744419524f72448b7244dc71c49f6fdd0470f25e1952466fdd056e74c519524c6db3256db3265dae616d9e116d9e125d9baa6d9e136d9e145d9bab0fdd046c725e19525a6b972c6b972d6a9381693d22693da668a75d67414f67419a66b7626741556741a066b76367448b6744dc66b21d651fd9651fda651fdb639db6601db601ce2201ce236032be644e1f01ce2063b2be01ce2101ce1f5f3ecc623ad261970a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90125 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 9, 8, 4, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x541a7d541a7b7c1e607bf3a07a9b2c7a9d987941847873b604507577aa957660fb04506d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90126 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 9, 8, 4, 0, 4, 0, 6, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (63, 0x911d7992caea8f3d9792cae9911d7a9063738f3da38f3d4f8e63ea8e646d523ea68d71c58c36e18bc1858a41848973b616463088b6e23d62381646256fd7678771aa1952546fd76886f33b19524885d23485d23c85d2386fd7668471a81952600fd7678471aa1952640fd76883f33b19525c01c8438263e701c8448269033026f02fbd8901c8428263e401c8418171832db0362c421223a6eb80d21e0446c9063d847f71300446d32a169d7e51e72a169c7e3ab6293d847df130195400)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90127 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 9, 8, 4, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90128 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 9, 8, 4, 0, 4, 0, 6, 4, 1] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (75, 0x911d58acc5b338ce332a1ad695d360a5b71fabefadaa5d128f3d1fa9c6a49c12b09c12ae7c1e56a8610e7a9b2b7a9d97794142a860b504507477aa94a7685304506c38ce362a1ad4a62a80a5b71ca443e9a443cca31aeca2b76ba1b76ba0efaf075f989f92b19e45e204507c9dc6fa9b16715516eb9c170b9c16c79c16c89b169699aa2b4b1834523e9f9864aa9ae12299bc17499b0f4b18334a9db24a9e5e4a9e5f499d734330e641170c4116f3433d319864ac97720b96c02b41170d433d2e94d7d441170295e8d1403e1a3fc3c23e73b394deb1933d4a39540e395431411686)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90129 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 8, 4, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90130 : ∃ w, groupOk (mkPar 12 5) tab12 300 [10, 8, 4, 0, 4, 0, 6, 4, 1] 11 2047 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xb03b16ad4943af4940ae1746ad4947)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90131 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 4, 0, 4, 0, 6, 4, 1] 11 318 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90132 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 0, 6, 4, 1] 9 70 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90133 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 6, 4, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90134 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 4, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90135 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 4, 0, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90136 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 0, 6, 4, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90137 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 4, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90138 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 4, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90139 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90140 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 4, 0, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90141 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 0, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90142 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 4, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90143 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 4, 4, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90144 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 4, 4, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90145 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 4, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90146 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 4, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90147 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 4, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90148 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 4, 4, 0, 6, 4, 1] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90149 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 4, 0, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90150 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 4, 0, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90151 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 4, 4, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90152 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 2, 4, 4, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90153 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 4, 4, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90154 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 4, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90155 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 4, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90156 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 4, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90157 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 4, 4, 0, 6, 4, 1] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90158 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 4, 0, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90159 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2253
