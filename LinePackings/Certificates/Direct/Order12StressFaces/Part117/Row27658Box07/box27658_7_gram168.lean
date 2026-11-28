module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.Bounds

/-! # Gram checks for row 27658 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_7_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram130_right.bind (run row27658Orientation.signs 7 0x7154547171545471854171545471))).map Grid.toRows)
private def box27658_7_gram168_run0 : Option (Grid 12) := box27658_7_gram168_run0Rows.map Grid.ofRows
private theorem box27658_7_gram168_run0_eq : (box27658_7_gram130_right.bind (run row27658Orientation.signs 7 0x7154547171545471854171545471)) = box27658_7_gram168_run0 := by decide +kernel

private theorem box27658_7_gram168_run : box27658_7_gram130_right.bind (run row27658Orientation.signs 7 0x7154547171545471854171545471) = box27658_7_gram168_run0 :=
  box27658_7_gram168_run0_eq

private def box27658_7_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram168_run0 0 0 0 7 (140334072214764) false).map Grid.toRows)
private def box27658_7_gram168_left : Option (Grid 12) := box27658_7_gram168_leftRows.map Grid.ofRows
private theorem box27658_7_gram168_left_eq : splitChild? row27658Orientation.signs box27658_7_gram168_run0 0 0 0 7 (140334072214764) false = box27658_7_gram168_left := by decide +kernel

private def box27658_7_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram168_run0 0 0 0 7 (140334072214764) true).map Grid.toRows)
private def box27658_7_gram168_right : Option (Grid 12) := box27658_7_gram168_rightRows.map Grid.ofRows
private theorem box27658_7_gram168_right_eq : splitChild? row27658Orientation.signs box27658_7_gram168_run0 0 0 0 7 (140334072214764) true = box27658_7_gram168_right := by decide +kernel

private def box27658_7_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram168_left.bind (run row27658Orientation.signs 32 0x9053534140318571847143718071507143509540b384715490535471507153414031435095407154905354714371507153414031435095407154905354714371534140314350954071545471507171545471437171545471))).map Grid.toRows)
private def box27658_7_gram169_run0 : Option (Grid 12) := box27658_7_gram169_run0Rows.map Grid.ofRows
private theorem box27658_7_gram169_run0_eq : (box27658_7_gram168_left.bind (run row27658Orientation.signs 32 0x9053534140318571847143718071507143509540b384715490535471507153414031435095407154905354714371507153414031435095407154905354714371534140314350954071545471507171545471437171545471)) = box27658_7_gram169_run0 := by decide +kernel

private def box27658_7_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram169_run0.bind (run row27658Orientation.signs 12 0x9053534140318571847143718071507143509540b3847154))).map Grid.toRows)
private def box27658_7_gram169_run32 : Option (Grid 12) := box27658_7_gram169_run32Rows.map Grid.ofRows
private theorem box27658_7_gram169_run32_eq : (box27658_7_gram169_run0.bind (run row27658Orientation.signs 12 0x9053534140318571847143718071507143509540b3847154)) = box27658_7_gram169_run32 := by decide +kernel

private theorem box27658_7_gram169_run : box27658_7_gram168_left.bind (run row27658Orientation.signs 44 0x9053534140318571847143718071507143509540b384715490535471507153414031435095407154905354714371507153414031435095407154905354714371534140314350954071545471507171545471437171545471) = box27658_7_gram169_run32 :=
  run_from_eq row27658Orientation.signs 32 12 0x9053534140318571847143718071507143509540b384715490535471507153414031435095407154905354714371507153414031435095407154905354714371534140314350954071545471507171545471437171545471 box27658_7_gram169_run0_eq (box27658_7_gram169_run32_eq)

private def box27658_7_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram169_run32 0 0 0 7 (126761178398596) false).map Grid.toRows)
private def box27658_7_gram169_left : Option (Grid 12) := box27658_7_gram169_leftRows.map Grid.ofRows
private theorem box27658_7_gram169_left_eq : splitChild? row27658Orientation.signs box27658_7_gram169_run32 0 0 0 7 (126761178398596) false = box27658_7_gram169_left := by decide +kernel

private def box27658_7_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram169_run32 0 0 0 7 (126761178398596) true).map Grid.toRows)
private def box27658_7_gram169_right : Option (Grid 12) := box27658_7_gram169_rightRows.map Grid.ofRows
private theorem box27658_7_gram169_right_eq : splitChild? row27658Orientation.signs box27658_7_gram169_run32 0 0 0 7 (126761178398596) true = box27658_7_gram169_right := by decide +kernel

private def box27658_7_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram169_left.bind (run row27658Orientation.signs 32 0x816261528132613282b18271527165ba86b921b8b587b5a6b29698759265b17485718271b721b6219740954065ba6197b296b184b193819392539053b64253417621435098409740b5409540b296b695b2849174649364539253905365326132b28182715271427150715341b170217043509740b54095402130b0845074b283b0838273807342539053537143714071327097307310))).map Grid.toRows)
private def box27658_7_gram170_run0 : Option (Grid 12) := box27658_7_gram170_run0Rows.map Grid.ofRows
private theorem box27658_7_gram170_run0_eq : (box27658_7_gram169_left.bind (run row27658Orientation.signs 32 0x816261528132613282b18271527165ba86b921b8b587b5a6b29698759265b17485718271b721b6219740954065ba6197b296b184b193819392539053b64253417621435098409740b5409540b296b695b2849174649364539253905365326132b28182715271427150715341b170217043509740b54095402130b0845074b283b0838273807342539053537143714071327097307310)) = box27658_7_gram170_run0 := by decide +kernel

private def box27658_7_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram170_run0.bind (run row27658Orientation.signs 32 0x816261528132613282b18271527165ba86b921b8b587b5a6b29698759265b17485718271b721b6219740954065ba6197b296b184b193819392539053b64253417621435098409740b5409540b296b695b28491746493))).map Grid.toRows)
private def box27658_7_gram170_run32 : Option (Grid 12) := box27658_7_gram170_run32Rows.map Grid.ofRows
private theorem box27658_7_gram170_run32_eq : (box27658_7_gram170_run0.bind (run row27658Orientation.signs 32 0x816261528132613282b18271527165ba86b921b8b587b5a6b29698759265b17485718271b721b6219740954065ba6197b296b184b193819392539053b64253417621435098409740b5409540b296b695b28491746493)) = box27658_7_gram170_run32 := by decide +kernel

private def box27658_7_gram170_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram170_run32.bind (run row27658Orientation.signs 11 0x816261528132613282b18271527165ba86b921b8b587))).map Grid.toRows)
private def box27658_7_gram170_run64 : Option (Grid 12) := box27658_7_gram170_run64Rows.map Grid.ofRows
private theorem box27658_7_gram170_run64_eq : (box27658_7_gram170_run32.bind (run row27658Orientation.signs 11 0x816261528132613282b18271527165ba86b921b8b587)) = box27658_7_gram170_run64 := by decide +kernel

private theorem box27658_7_gram170_run : box27658_7_gram169_left.bind (run row27658Orientation.signs 75 0x816261528132613282b18271527165ba86b921b8b587b5a6b29698759265b17485718271b721b6219740954065ba6197b296b184b193819392539053b64253417621435098409740b5409540b296b695b2849174649364539253905365326132b28182715271427150715341b170217043509740b54095402130b0845074b283b0838273807342539053537143714071327097307310) = box27658_7_gram170_run64 :=
  run_from_eq row27658Orientation.signs 32 43 0x816261528132613282b18271527165ba86b921b8b587b5a6b29698759265b17485718271b721b6219740954065ba6197b296b184b193819392539053b64253417621435098409740b5409540b296b695b2849174649364539253905365326132b28182715271427150715341b170217043509740b54095402130b0845074b283b0838273807342539053537143714071327097307310 box27658_7_gram170_run0_eq (run_from_eq row27658Orientation.signs 32 11 0x816261528132613282b18271527165ba86b921b8b587b5a6b29698759265b17485718271b721b6219740954065ba6197b296b184b193819392539053b64253417621435098409740b5409540b296b695b28491746493 box27658_7_gram170_run32_eq (box27658_7_gram170_run64_eq))

def box27658_7_gram170 : Tree 12 := .close 75 0x816261528132613282b18271527165ba86b921b8b587b5a6b29698759265b17485718271b721b6219740954065ba6197b296b184b193819392539053b64253417621435098409740b5409540b296b695b2849174649364539253905365326132b28182715271427150715341b170217043509740b54095402130b0845074b283b0838273807342539053537143714071327097307310
private theorem box27658_7_gram170_checked : box27658_7_gram170.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram169_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram170_run (by decide +kernel)

private def box27658_7_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram169_right.bind (run row27658Orientation.signs 32 0xb590954090539540b384b08490535341403143509540b7815341403143504250b740b184b084b193915390535341403143509540b3849174b083905386727632437180715071327097407310))).map Grid.toRows)
private def box27658_7_gram171_run0 : Option (Grid 12) := box27658_7_gram171_run0Rows.map Grid.ofRows
private theorem box27658_7_gram171_run0_eq : (box27658_7_gram169_right.bind (run row27658Orientation.signs 32 0xb590954090539540b384b08490535341403143509540b7815341403143504250b740b184b084b193915390535341403143509540b3849174b083905386727632437180715071327097407310)) = box27658_7_gram171_run0 := by decide +kernel

private def box27658_7_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram171_run0.bind (run row27658Orientation.signs 6 0xb590954090539540b384b084))).map Grid.toRows)
private def box27658_7_gram171_run32 : Option (Grid 12) := box27658_7_gram171_run32Rows.map Grid.ofRows
private theorem box27658_7_gram171_run32_eq : (box27658_7_gram171_run0.bind (run row27658Orientation.signs 6 0xb590954090539540b384b084)) = box27658_7_gram171_run32 := by decide +kernel

private theorem box27658_7_gram171_run : box27658_7_gram169_right.bind (run row27658Orientation.signs 38 0xb590954090539540b384b08490535341403143509540b7815341403143504250b740b184b084b193915390535341403143509540b3849174b083905386727632437180715071327097407310) = box27658_7_gram171_run32 :=
  run_from_eq row27658Orientation.signs 32 6 0xb590954090539540b384b08490535341403143509540b7815341403143504250b740b184b084b193915390535341403143509540b3849174b083905386727632437180715071327097407310 box27658_7_gram171_run0_eq (box27658_7_gram171_run32_eq)

private def box27658_7_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram171_run32 0 0 0 7 (133547625306680) false).map Grid.toRows)
private def box27658_7_gram171_left : Option (Grid 12) := box27658_7_gram171_leftRows.map Grid.ofRows
private theorem box27658_7_gram171_left_eq : splitChild? row27658Orientation.signs box27658_7_gram171_run32 0 0 0 7 (133547625306680) false = box27658_7_gram171_left := by decide +kernel

private def box27658_7_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram171_run32 0 0 0 7 (133547625306680) true).map Grid.toRows)
private def box27658_7_gram171_right : Option (Grid 12) := box27658_7_gram171_rightRows.map Grid.ofRows
private theorem box27658_7_gram171_right_eq : splitChild? row27658Orientation.signs box27658_7_gram171_run32 0 0 0 7 (133547625306680) true = box27658_7_gram171_right := by decide +kernel

private def box27658_7_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram171_left.bind (run row27658Orientation.signs 32 0x217021b8b296b176b6a5b69561759265527421749253615365325341b59082704270954065bab0845074b6738073905376325371437182714071327021707310))).map Grid.toRows)
private def box27658_7_gram172_run0 : Option (Grid 12) := box27658_7_gram172_run0Rows.map Grid.ofRows
private theorem box27658_7_gram172_run0_eq : (box27658_7_gram171_left.bind (run row27658Orientation.signs 32 0x217021b8b296b176b6a5b69561759265527421749253615365325341b59082704270954065bab0845074b6738073905376325371437182714071327021707310)) = box27658_7_gram172_run0 := by decide +kernel

private theorem box27658_7_gram172_run : box27658_7_gram171_left.bind (run row27658Orientation.signs 32 0x217021b8b296b176b6a5b69561759265527421749253615365325341b59082704270954065bab0845074b6738073905376325371437182714071327021707310) = box27658_7_gram172_run0 :=
  box27658_7_gram172_run0_eq

def box27658_7_gram172 : Tree 12 := .close 32 0x217021b8b296b176b6a5b69561759265527421749253615365325341b59082704270954065bab0845074b6738073905376325371437182714071327021707310
private theorem box27658_7_gram172_checked : box27658_7_gram172.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram171_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram172_run (by decide +kernel)

private def box27658_7_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram171_right.bind (run row27658Orientation.signs 23 0x65ba65b8b5a6b6a5b6958675653286715341b590954065bab084b673527361739053763243718071507132707310))).map Grid.toRows)
private def box27658_7_gram173_run0 : Option (Grid 12) := box27658_7_gram173_run0Rows.map Grid.ofRows
private theorem box27658_7_gram173_run0_eq : (box27658_7_gram171_right.bind (run row27658Orientation.signs 23 0x65ba65b8b5a6b6a5b6958675653286715341b590954065bab084b673527361739053763243718071507132707310)) = box27658_7_gram173_run0 := by decide +kernel

private theorem box27658_7_gram173_run : box27658_7_gram171_right.bind (run row27658Orientation.signs 23 0x65ba65b8b5a6b6a5b6958675653286715341b590954065bab084b673527361739053763243718071507132707310) = box27658_7_gram173_run0 :=
  box27658_7_gram173_run0_eq

def box27658_7_gram173 : Tree 12 := .close 23 0x65ba65b8b5a6b6a5b6958675653286715341b590954065bab084b673527361739053763243718071507132707310
private theorem box27658_7_gram173_checked : box27658_7_gram173.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram171_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram173_run (by decide +kernel)

def box27658_7_gram171 : Tree 12 := .split 38 0xb590954090539540b384b08490535341403143509540b7815341403143504250b740b184b084b193915390535341403143509540b3849174b083905386727632437180715071327097407310 0 7 (133547625306680) box27658_7_gram172 box27658_7_gram173
private theorem box27658_7_gram171_checked : box27658_7_gram171.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram169_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram171_run box27658_7_gram171_left_eq box27658_7_gram171_right_eq box27658_7_gram172_checked box27658_7_gram173_checked

def box27658_7_gram169 : Tree 12 := .split 44 0x9053534140318571847143718071507143509540b384715490535471507153414031435095407154905354714371507153414031435095407154905354714371534140314350954071545471507171545471437171545471 0 7 (126761178398596) box27658_7_gram170 box27658_7_gram171
private theorem box27658_7_gram169_checked : box27658_7_gram169.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram168_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram169_run box27658_7_gram169_left_eq box27658_7_gram169_right_eq box27658_7_gram170_checked box27658_7_gram171_checked

private def box27658_7_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram168_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_7_gram174_run0 : Option (Grid 12) := box27658_7_gram174_run0Rows.map Grid.ofRows
private theorem box27658_7_gram174_run0_eq : (box27658_7_gram168_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_7_gram174_run0 := by decide +kernel

private theorem box27658_7_gram174_run : box27658_7_gram168_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_7_gram174_run0 :=
  box27658_7_gram174_run0_eq

def box27658_7_gram174 : Tree 12 := .close 1 0x7210
private theorem box27658_7_gram174_checked : box27658_7_gram174.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram168_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram174_run (by decide +kernel)

def box27658_7_gram168 : Tree 12 := .split 7 0x7154547171545471854171545471 0 7 (140334072214764) box27658_7_gram169 box27658_7_gram174
theorem box27658_7_gram168_checked : box27658_7_gram168.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram130_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram168_run box27658_7_gram168_left_eq box27658_7_gram168_right_eq box27658_7_gram169_checked box27658_7_gram174_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
