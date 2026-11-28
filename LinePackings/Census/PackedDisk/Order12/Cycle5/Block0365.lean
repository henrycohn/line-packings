module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0365

private def images : List Nat := [
  0x55c235e6c8a4ab122169808e3328a12215b008e3324a8b08035e6eaac6940804551f689db29b88035eb06ac6933ab78804c22a488d944051e2449a75100244af0ab4ef341b79804e22a889a58405a22551e701152a88d043accab8c025e6c8a46b01152b88cd442ae8204025aaa93ced00954991c965a06121f5b00903324ab284024e2c49df4a284024e2c49df79204025dea89db5a204025dea89db200912b9191551c6341b5b004e22a489d5c605a246246bab60605a647246b12215900ca232ce01152b08d043a8c33ab3b004c22a0800914b919154dc6121b5900ca23ad0ab50204ae4544ef01152a88cd442ce12216900ca2328e9288015aa8834ef92880156e86bcf1b410204aa453cedac10204ae453cedb8910900ca2328e03e8a25e2c9a46734902052e4545ed3410204ae4551ed3288014ae8855af1598605224549e9a808a908d043acca100242a3679e6c0410235aae9acad64d4405a22451e73204024aeaa45ed04d8455e3479c69a3ec812a20232676594405222449e73204024a0aa5ded1100673293b452a1100662a56a452f32040242aa95ded130c02522a95de96008aa08d2442ce02046849b7595f41100673277aa62a30048a118f546761180463ab69a570100ceb1154626323204025a8a9c5ed3100242ad47c66c31002532d48cd2e320402524ab45eda99d68804c22a483100242ad2a3e2c1100683a77aad2c308045221493db7100ce99149646f4a308035a2e9ac69100cea9153646c88b08035a6eaac691008ca9a1772e48030803522e9ac6911006731534c6f4020469368b2be3611006732d54ce2a6388035a70aac69320402524a8dded69a179804e22a8869a169804e22a883100242a927de2c1100683ad55cd2c7308015a6aa44e96008aa08d2442ee30048a119155a6e819d69804c22a88308045224fa5db01180463ac99d570300489118f552361180463a09add72100ce89149652f2300489119455a2e80912a00ca232ce40952a00cc23ad01180463a13b5568038c245a70ab4ab1100662916a49f011804531d4b4533]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14600 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x1c4be0aef299514ca0594df24a67455a0d0712e29253372ad066389708ab4192245932ad0621653cd4d6ea28b0cc4e3f1098fba49a99f12533b4b6a9293b9cc7f24c8e25b31c4bfc38976519dc922458a448b12869775033f98fe49b0b29ba16536c2ca6c9f166e2aa6ec554decaa9ac1553743c46a66d17c0da2f79d45b02aa6f2751678aa9bc1553943a8b6a70d018da2f69b45ee35553e640d80a20ef119fb73040385f0b58b15a38e25eb1c4b74494cb0ab4178e25b61c4b8050eb789a99a12532e234966419fe47f24c0e25b01c4bec3897306cdfc85992c09c6623124c02ca818b2df1116c5c2a96684c9d805992a09c58222b0dc38f968696330b323a138d941d239839f9f041b1408362c0858c008af7),
      (8, 0x4c857696ac55612d42341f54340841653809a99fa4ec56)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14601 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14602 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] 6 39 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (18, 0x1bc9a4b6b4d04b68f2ca90b91921a3522eb6934eccce6c82ca6e0213042845ee46879d9521ab11f77603d46bc186570913ad8633)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14603 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14604 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] 5 22 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (9, 0x3f92117c34ecf45581e09183b9227750c28ea1865c890ab8b9b2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14605 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14606 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x8a77496d4cd6d72ad452454b223d9632616c64c2572468ac23615846c6b08d9453ba69ca6ef5791c67296a5475d58a48ad2847c6508f4ce53759f30851eeea2729be5364779ca5c54991c62922fca11f69ca6f52262065c8fc501880a0310344610688c214b91c097244328483e80dbbd01b788a774f334b8e669714e52d599a5a914915e508f54dc54f9f30831eeea6729beccd37c9ca5c7334dde292304a11f79b8b3b2262025c8fcc9459d99a6f525153e669bacb91c194242125166e44dbbc7bbaa8c775318eea215dd3c2bba68a48bd0447d6008fcc011f88923eb0e47de1c8fb4391ea8723d31246f21c8f8c4920d8724210e483e00910c2a45e8548c10a917e1522bc2a4568548b10446f2008e0c011c0),
      (39, 0x114eea6da9a0df53e28a48bb6447e6248fbde4591c28bd91246ff0a2fbc49210c03a4d14ee96da99b5f69558a48ab6447b629dd45b5340b5cab9149172c88fc4491f6bc8b1f6b9586248df5ae58889241f7673f6c67e6d8cfccae48d5791642c635cc491bdb18bef76749ab08f8dc9221)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14607 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14608 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] 7 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (6, 0x3189806312ffc42609884b8310970c3920e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14609 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 4, 1, 0, 3, 1, 0, 1, 0] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14610 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 3, 1, 0, 1, 0] 8 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14611 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 3, 1, 0, 1, 0] 7 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x64864e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14612 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 1, 0] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14613 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14614 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14615 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14616 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14617 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14618 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14619 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14620 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14621 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14622 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14623 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 4, 2, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14624 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 2, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14625 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14626 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14627 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 3, 1, 0, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14628 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 3, 1, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14629 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 1, 3, 1, 0, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14630 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 3, 1, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14631 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 1, 0, 0, 1, 3, 1, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14632 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 0, 0, 1, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14633 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 3, 1, 0, 1, 0] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14634 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 3, 1, 0, 1, 0] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14635 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14636 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 3, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14637 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 1, 0, 1, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14638 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 0, 1, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14639 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 1, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0365
