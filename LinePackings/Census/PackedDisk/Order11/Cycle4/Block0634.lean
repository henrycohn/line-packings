module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0634

private def images : List Nat := [
  0x104653992ac520000826291079c801219253a913808232992855e91208091a0f6d5602204a331f1a4c001188e62a514a04024152755a7308102214c9d1e01188c43a33aac0450a8663e3349802239489d60d1180e43092a2a220188e532159a54020a8663e3348004128cc7c6691181053892a3120208ca72255834041219034a8e580c41394c85669aca2f51d82011202184c43a33aac022190c542b27900c70a6a45227011426228e9c4ec201ca30a71450023110c742b3580482195074ead000826214e9c4e0208ca932157a4043094e44ab06808813206951cb000001b1275100f1225520170331f38d183480cb2bc04551029b0d07808ca205359a029b0c07555149451618159a9e92d40453d029b0d0a89127900b819862004873233554c40090e6562a9d04893c805c0cc7c6b260d2032cb40114f40a6c3428244a240356670944019149c5ed7cab151da0120a244293010ef5314023228155c69325548dd02acc0abd4404e2869c606115411933740061220462e6ea008aa44c26c90e13a12a80c54b1401224f201703304401990455ea9004674544ab512008cc8a8957225484d23638ab300045526613da8808c022a0e9a5959c2a91b1c5598147a8809c50d38c138bd83480cb2800453d029b0d00008c7a05359a150115240a2c33a42442a402dc66544884c805b8cc1288034a914bdb20115440a2c33a40232881456670944019128be8d110066391592a00119945126e441f0ac94768048289860110e8ceab78e359258401972a0910018ab73123ace2b710066890401a4aa45ed011c6152706ad267100262a558a448718159b22b289040194cace2f01102341d49ada24100682a557b655011423262c75240230464add0012081566e5b4f3899d5008ad4280482052ab96d38086121d0ab5737c6b251da0120a2700cc41271550043090c7566b8c66fa28ed009050098604e2a7a4a24008a71ab264404309126522b7c1ca9540438d2c1a6919bd8601152a008a1193163954011823266e84aa2440062adcc64c045184fa220e6008a30a34448ce1008854e346d22674c022b50a74cd0a80456a14680048612af54d8620052542af4b980228c29c51465404518517a252689143022a2384a3009074d356a6b19b0ef00945409c60566c8aca8138c085593596a2618138a9e92d04c3027153d251be35925840196f9468c1a406595c64081092a8d2b84c302b354525,
  0x450a12434efa00c26448a4be920100a789076ca005118e119358480450a0c34d2ea026e88d893a8808d1d31b1275101493a23624ea202547446c49d440522e98d893a8807ce911b1275100001050521a77c8023124c53d31a100a141869a5d4a3e711b127510000000c119255b8c40098874675581c6131049c554100ce4560a934a61008e532159a446011ca44eb0688803218e8566b0104643150ac9e02184c42a2f954482014683db59d2335b8693008c018027220c9aca00184c4127153c4a0110c942af3a844050c88be4d010c2621538d1e240090549d569c0430a88545f2680824324a75227]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25360 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 3, 0, 2, 3, 2, 0, 0, 0, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25361 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 5, 3, 0, 2, 3, 2, 0, 0, 0, 0, 4, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (76, 0xd93fc898b4c84898dc022bd901146c07d296c3e94b40228d6159d1a87d4a805e2e122d0bcb158dac8a06b743a5df80d59580d93fd098b4bc4898da22849806acad808afd80451cc1f3d260f9e92808a3884272a62139521093d007cb894084b920425ca0212e5874bbfc1ab2b21b27fb0b1a058613db42c893815506c09b03784607041eb1e80d595c0115fc008a3900451ce0111540088a6004454802229e0111490088bc00445b00222e00111730088bd00445e40222dc0111750088b902c2d881616be0b0b5e0485810242c0c1215fc090b040115fd01825900451d6010bd50212e28042f600451d8010bd6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25362 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 2, 3, 2, 0, 0, 0, 0, 4, 2, 1] 6 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (19, 0x10055446e00823f20741f90388fc81c87e40e63921171c908d0e4846c72423839211d1c908f0f04554741dc23920d11b801f8d431e06414a2311f3b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25363 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 2, 3, 2, 0, 0, 0, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25364 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 2, 3, 2, 0, 0, 0, 0, 4, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0x2d0cfd1686788b8362a5c1b762a9579954e840aa55e0501b342d1c19158aa40424f3e21279e2c0587158aa4caa55e8533a05280d8813c2c4c9814b44b0b05248d3291ca8ec8a4f4a432a8b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25365 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 3, 2, 0, 0, 0, 0, 4, 2, 1] 7 30 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x5e08f6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25366 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 2, 0, 0, 0, 0, 4, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25367 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 2, 0, 0, 0, 0, 4, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25368 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 3, 2, 0, 0, 0, 0, 4, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0x680bba33053e9942c88c63f30610bd9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25369 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 3, 3, 2, 0, 0, 0, 0, 4, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (23, 0x1b44920da24506d10f73687da1d43dece41e0e720f953687b81c03b7ce01ebc700f3238072a1b4491cda244e6d10f63687d99c03ae4e01c1c6e0bcd3686da9b43764da1ab06b16dc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25370 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 3, 2, 0, 0, 0, 0, 4, 2, 1] 5 13 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25371 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 2, 0, 3, 3, 2, 0, 0, 0, 0, 4, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (77, 0x9b48054b99e3a5ccf192e679a9733cc4e87a625ccf2d3690049733ca4b99e71fc900cfe48087d22ba3e915e9f48aecfa45787d22d64805f5a5c8b89324a889722e14385f52148fd0f201f47900f346007d9f4c1c52017d28c00f93e98392402f8d1801da7f3a603f9d309f4c2492a56e67d30934915ba1f4c28cfa614c7d30a43e9852a402f88fe74c47d309f3e9854238402cfa613c7f3a633e98501f4c2a50e17c8853a453c807a1e403b91801d88a0f8a448672a1c2f110e179c853a463e984b9f4c29d0420167f3a653e984d1f4c261021fa87d30a13e984c9fce990fe74cc7d30a23d01329e40364f201a2770113)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25372 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 2, 0, 3, 3, 2, 0, 0, 0, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25373 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 0, 3, 3, 2, 0, 0, 0, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25374 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 3, 2, 0, 0, 0, 0, 4, 2, 1] 5 23 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (43, 0x29459914a2cfaa51640528ae32c455754a2aaaa815cb570ac1a94598d4a2cf8a5163f528ae2ab854f94a278ea5138356a2cba9459ed4a2c7c9b1ef1528ae22a0594d4a2aa8a815ca540b40aa059cd565b747f3abb528b3d29458f5363db2a816305312ed1fceaf14a278ca21bd14d8f482804a78c63ff6631ff94385e7a7c83a8f201b4660a79)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25375 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 3, 2, 0, 0, 0, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25376 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 3, 2, 0, 0, 0, 0, 4, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (26, 0x1722b4ab9154d5e0ad62e456c5782aa2bc15ad5e0ac32f053f9722964b9147e5c89f4ae455cd722b72b915295e0a752e89b9972276eb913b05c89b6adc5df9661784b30bcb5985e6acc2f316a2508b30bca)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25377 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 2, 0, 0, 0, 0, 4, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25378 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 2, 0, 0, 0, 0, 4, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25379 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 0, 0, 4, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25380 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 4, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25381 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 4, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25382 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25383 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0xbe910a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25384 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x3142dd9841720c11348)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25385 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (21, 0xeb14e574943db9c6cad8c064ce40bdf719935b38539dc20642df4b696e1436b6cbb79b0b2f6d67d9a6aacbcb4ca1ada2cd0ece326d66342eb28a105925dc8c600ea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25386 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] 2 1 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x3b92df9c201d0ed0bdc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25387 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25388 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25389 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0x7f9d17c18b425ea65e30b651c88bec343c13360a2a9d0c016185b291c219b4a0c24cf0515a68105cd3fc487a0065ecff2cb67ec8bebe856adf216f2f615a97a8aa63d45691e602b4f1134d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25390 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25391 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25392 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (9, 0x12328fa900d93c786a7a3851fb1b0b978c05bfc5c2e3628171b12134a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25393 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25394 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25395 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25396 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25397 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25398 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 2, 0, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x25c3e432d0094958598ca04cb64c3e4525910b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25399 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 2, 0, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x2861d07361f9da005f04f803ae7a29c93a13129c00c84c07e7a603f41301f9f980fd0cd07e566c3f47361fa29a0fca4c87e5a502663301fa4)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0634
