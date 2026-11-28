module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram2864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2863_left.bind (run row27686Orientation.signs 3 0x637275a13210))).map Grid.toRows)
private def box27686_31_gram2864_run0 : Option (Grid 12) := box27686_31_gram2864_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2864_run0_eq : (box27686_31_gram2863_left.bind (run row27686Orientation.signs 3 0x637275a13210)) = box27686_31_gram2864_run0 := by decide +kernel

private theorem box27686_31_gram2864_run : box27686_31_gram2863_left.bind (run row27686Orientation.signs 3 0x637275a13210) = box27686_31_gram2864_run0 :=
  box27686_31_gram2864_run0_eq

private def box27686_31_gram2864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2864_run0 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram2864_left : Option (Grid 12) := box27686_31_gram2864_leftRows.map Grid.ofRows
private theorem box27686_31_gram2864_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2864_run0 0 0 1 7 (-41300402572187) false = box27686_31_gram2864_left := by decide +kernel

private def box27686_31_gram2864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2864_run0 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram2864_right : Option (Grid 12) := box27686_31_gram2864_rightRows.map Grid.ofRows
private theorem box27686_31_gram2864_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2864_run0 0 0 1 7 (-41300402572187) true = box27686_31_gram2864_right := by decide +kernel

private def box27686_31_gram2865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2864_left.bind (run row27686Orientation.signs 6 0x5031537143a775a1a471a371))).map Grid.toRows)
private def box27686_31_gram2865_run0 : Option (Grid 12) := box27686_31_gram2865_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2865_run0_eq : (box27686_31_gram2864_left.bind (run row27686Orientation.signs 6 0x5031537143a775a1a471a371)) = box27686_31_gram2865_run0 := by decide +kernel

private theorem box27686_31_gram2865_run : box27686_31_gram2864_left.bind (run row27686Orientation.signs 6 0x5031537143a775a1a471a371) = box27686_31_gram2865_run0 :=
  box27686_31_gram2865_run0_eq

private def box27686_31_gram2865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2865_run0 0 0 3 7 (51527598439919) false).map Grid.toRows)
private def box27686_31_gram2865_left : Option (Grid 12) := box27686_31_gram2865_leftRows.map Grid.ofRows
private theorem box27686_31_gram2865_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2865_run0 0 0 3 7 (51527598439919) false = box27686_31_gram2865_left := by decide +kernel

private def box27686_31_gram2865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2865_run0 0 0 3 7 (51527598439919) true).map Grid.toRows)
private def box27686_31_gram2865_right : Option (Grid 12) := box27686_31_gram2865_rightRows.map Grid.ofRows
private theorem box27686_31_gram2865_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2865_run0 0 0 3 7 (51527598439919) true = box27686_31_gram2865_right := by decide +kernel

private def box27686_31_gram2866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2865_left.bind (run row27686Orientation.signs 32 0x61a52173a621321061a5a2732173a621321061a52173a621321061a52173a621321061a5a2732173321081732173a653765391439043635287a197314031327043a787a352739143a37143717031))).map Grid.toRows)
private def box27686_31_gram2866_run0 : Option (Grid 12) := box27686_31_gram2866_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2866_run0_eq : (box27686_31_gram2865_left.bind (run row27686Orientation.signs 32 0x61a52173a621321061a5a2732173a621321061a52173a621321061a52173a621321061a5a2732173321081732173a653765391439043635287a197314031327043a787a352739143a37143717031)) = box27686_31_gram2866_run0 := by decide +kernel

private def box27686_31_gram2866_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2866_run0.bind (run row27686Orientation.signs 7 0x61a52173a621321061a5a2732173))).map Grid.toRows)
private def box27686_31_gram2866_run32 : Option (Grid 12) := box27686_31_gram2866_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2866_run32_eq : (box27686_31_gram2866_run0.bind (run row27686Orientation.signs 7 0x61a52173a621321061a5a2732173)) = box27686_31_gram2866_run32 := by decide +kernel

private theorem box27686_31_gram2866_run : box27686_31_gram2865_left.bind (run row27686Orientation.signs 39 0x61a52173a621321061a5a2732173a621321061a52173a621321061a52173a621321061a5a2732173321081732173a653765391439043635287a197314031327043a787a352739143a37143717031) = box27686_31_gram2866_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x61a52173a621321061a5a2732173a621321061a52173a621321061a52173a621321061a5a2732173321081732173a653765391439043635287a197314031327043a787a352739143a37143717031 box27686_31_gram2866_run0_eq (box27686_31_gram2866_run32_eq)

private def box27686_31_gram2866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2866_run32 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram2866_left : Option (Grid 12) := box27686_31_gram2866_leftRows.map Grid.ofRows
private theorem box27686_31_gram2866_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2866_run32 0 0 1 10 (125664754436259) false = box27686_31_gram2866_left := by decide +kernel

private def box27686_31_gram2866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2866_run32 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram2866_right : Option (Grid 12) := box27686_31_gram2866_rightRows.map Grid.ofRows
private theorem box27686_31_gram2866_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2866_run32 0 0 1 10 (125664754436259) true = box27686_31_gram2866_right := by decide +kernel

private def box27686_31_gram2867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2866_left.bind (run row27686Orientation.signs 32 0x409898b680738471862186b996b898b6827381739671403186217621984084a743a7617587a382a380a3a273827381732173a073807387a175a182a1a471a37176213210))).map Grid.toRows)
private def box27686_31_gram2867_run0 : Option (Grid 12) := box27686_31_gram2867_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2867_run0_eq : (box27686_31_gram2866_left.bind (run row27686Orientation.signs 32 0x409898b680738471862186b996b898b6827381739671403186217621984084a743a7617587a382a380a3a273827381732173a073807387a175a182a1a471a37176213210)) = box27686_31_gram2867_run0 := by decide +kernel

private def box27686_31_gram2867_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2867_run0.bind (run row27686Orientation.signs 2 0x409898b6))).map Grid.toRows)
private def box27686_31_gram2867_run32 : Option (Grid 12) := box27686_31_gram2867_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2867_run32_eq : (box27686_31_gram2867_run0.bind (run row27686Orientation.signs 2 0x409898b6)) = box27686_31_gram2867_run32 := by decide +kernel

private theorem box27686_31_gram2867_run : box27686_31_gram2866_left.bind (run row27686Orientation.signs 34 0x409898b680738471862186b996b898b6827381739671403186217621984084a743a7617587a382a380a3a273827381732173a073807387a175a182a1a471a37176213210) = box27686_31_gram2867_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x409898b680738471862186b996b898b6827381739671403186217621984084a743a7617587a382a380a3a273827381732173a073807387a175a182a1a471a37176213210 box27686_31_gram2867_run0_eq (box27686_31_gram2867_run32_eq)

def box27686_31_gram2867 : Tree 12 := .close 34 0x409898b680738471862186b996b898b6827381739671403186217621984084a743a7617587a382a380a3a273827381732173a073807387a175a182a1a471a37176213210
private theorem box27686_31_gram2867_checked : box27686_31_gram2867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2866_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2867_run (by decide +kernel)

private def box27686_31_gram2868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2866_right.bind (run row27686Orientation.signs 32 0x763276917681976186b963b996b8b39898b6967197318621984086b996b884a798b66175827381738073914387a196714031862176219840321084a743a7617587a382a3a273827381732173807387a175a182a1a471a37176213210))).map Grid.toRows)
private def box27686_31_gram2868_run0 : Option (Grid 12) := box27686_31_gram2868_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2868_run0_eq : (box27686_31_gram2866_right.bind (run row27686Orientation.signs 32 0x763276917681976186b963b996b8b39898b6967197318621984086b996b884a798b66175827381738073914387a196714031862176219840321084a743a7617587a382a3a273827381732173807387a175a182a1a471a37176213210)) = box27686_31_gram2868_run0 := by decide +kernel

private def box27686_31_gram2868_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2868_run0.bind (run row27686Orientation.signs 14 0x763276917681976186b963b996b8b39898b6967197318621984086b9))).map Grid.toRows)
private def box27686_31_gram2868_run32 : Option (Grid 12) := box27686_31_gram2868_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2868_run32_eq : (box27686_31_gram2868_run0.bind (run row27686Orientation.signs 14 0x763276917681976186b963b996b8b39898b6967197318621984086b9)) = box27686_31_gram2868_run32 := by decide +kernel

private theorem box27686_31_gram2868_run : box27686_31_gram2866_right.bind (run row27686Orientation.signs 46 0x763276917681976186b963b996b8b39898b6967197318621984086b996b884a798b66175827381738073914387a196714031862176219840321084a743a7617587a382a3a273827381732173807387a175a182a1a471a37176213210) = box27686_31_gram2868_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x763276917681976186b963b996b8b39898b6967197318621984086b996b884a798b66175827381738073914387a196714031862176219840321084a743a7617587a382a3a273827381732173807387a175a182a1a471a37176213210 box27686_31_gram2868_run0_eq (box27686_31_gram2868_run32_eq)

def box27686_31_gram2868 : Tree 12 := .close 46 0x763276917681976186b963b996b8b39898b6967197318621984086b996b884a798b66175827381738073914387a196714031862176219840321084a743a7617587a382a3a273827381732173807387a175a182a1a471a37176213210
private theorem box27686_31_gram2868_checked : box27686_31_gram2868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2866_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2868_run (by decide +kernel)

def box27686_31_gram2866 : Tree 12 := .split 39 0x61a52173a621321061a5a2732173a621321061a52173a621321061a52173a621321061a5a2732173321081732173a653765391439043635287a197314031327043a787a352739143a37143717031 1 10 (125664754436259) box27686_31_gram2867 box27686_31_gram2868
private theorem box27686_31_gram2866_checked : box27686_31_gram2866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2865_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2866_run box27686_31_gram2866_left_eq box27686_31_gram2866_right_eq box27686_31_gram2867_checked box27686_31_gram2868_checked

private def box27686_31_gram2869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2865_right.bind (run row27686Orientation.signs 32 0x7621617576216175762161757621617576216175817387a19731762161a5827381732173a653765391439043635287a14031327043a787a35273a37143717031))).map Grid.toRows)
private def box27686_31_gram2869_run0 : Option (Grid 12) := box27686_31_gram2869_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2869_run0_eq : (box27686_31_gram2865_right.bind (run row27686Orientation.signs 32 0x7621617576216175762161757621617576216175817387a19731762161a5827381732173a653765391439043635287a14031327043a787a35273a37143717031)) = box27686_31_gram2869_run0 := by decide +kernel

private theorem box27686_31_gram2869_run : box27686_31_gram2865_right.bind (run row27686Orientation.signs 32 0x7621617576216175762161757621617576216175817387a19731762161a5827381732173a653765391439043635287a14031327043a787a35273a37143717031) = box27686_31_gram2869_run0 :=
  box27686_31_gram2869_run0_eq

private def box27686_31_gram2869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2869_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram2869_left : Option (Grid 12) := box27686_31_gram2869_leftRows.map Grid.ofRows
private theorem box27686_31_gram2869_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2869_run0 0 0 1 10 (125664754436259) false = box27686_31_gram2869_left := by decide +kernel

private def box27686_31_gram2869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2869_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram2869_right : Option (Grid 12) := box27686_31_gram2869_rightRows.map Grid.ofRows
private theorem box27686_31_gram2869_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2869_run0 0 0 1 10 (125664754436259) true = box27686_31_gram2869_right := by decide +kernel

private def box27686_31_gram2870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2869_left.bind (run row27686Orientation.signs 31 0x86b996b898b696718621984086b996b898b66175827381738073914384a1967186217621984084a743a7617587a382a3a2738173807387a175a1a471a371))).map Grid.toRows)
private def box27686_31_gram2870_run0 : Option (Grid 12) := box27686_31_gram2870_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2870_run0_eq : (box27686_31_gram2869_left.bind (run row27686Orientation.signs 31 0x86b996b898b696718621984086b996b898b66175827381738073914384a1967186217621984084a743a7617587a382a3a2738173807387a175a1a471a371)) = box27686_31_gram2870_run0 := by decide +kernel

private theorem box27686_31_gram2870_run : box27686_31_gram2869_left.bind (run row27686Orientation.signs 31 0x86b996b898b696718621984086b996b898b66175827381738073914384a1967186217621984084a743a7617587a382a3a2738173807387a175a1a471a371) = box27686_31_gram2870_run0 :=
  box27686_31_gram2870_run0_eq

def box27686_31_gram2870 : Tree 12 := .close 31 0x86b996b898b696718621984086b996b898b66175827381738073914384a1967186217621984084a743a7617587a382a3a2738173807387a175a1a471a371
private theorem box27686_31_gram2870_checked : box27686_31_gram2870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2869_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2870_run (by decide +kernel)

private def box27686_31_gram2871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2869_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671637186217621984086b996b898b6827381732173807387a184a1967170519731862132a0984086b996b884a798b6617582738173807350739143904387a196715371a051403186217621984084a743a7617587a382a3a2738173a0738073507387a175a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2871_run0 : Option (Grid 12) := box27686_31_gram2871_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2871_run0_eq : (box27686_31_gram2869_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671637186217621984086b996b898b6827381732173807387a184a1967170519731862132a0984086b996b884a798b6617582738173807350739143904387a196715371a051403186217621984084a743a7617587a382a3a2738173a0738073507387a175a182a1a471a371)) = box27686_31_gram2871_run0 := by decide +kernel

private def box27686_31_gram2871_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2871_run0.bind (run row27686Orientation.signs 26 0x63b996b8b39898b69671637186217621984086b996b898b6827381732173807387a184a1967170519731862132a0984086b996b8))).map Grid.toRows)
private def box27686_31_gram2871_run32 : Option (Grid 12) := box27686_31_gram2871_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2871_run32_eq : (box27686_31_gram2871_run0.bind (run row27686Orientation.signs 26 0x63b996b8b39898b69671637186217621984086b996b898b6827381732173807387a184a1967170519731862132a0984086b996b8)) = box27686_31_gram2871_run32 := by decide +kernel

private theorem box27686_31_gram2871_run : box27686_31_gram2869_right.bind (run row27686Orientation.signs 58 0x63b996b8b39898b69671637186217621984086b996b898b6827381732173807387a184a1967170519731862132a0984086b996b884a798b6617582738173807350739143904387a196715371a051403186217621984084a743a7617587a382a3a2738173a0738073507387a175a182a1a471a371) = box27686_31_gram2871_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x63b996b8b39898b69671637186217621984086b996b898b6827381732173807387a184a1967170519731862132a0984086b996b884a798b6617582738173807350739143904387a196715371a051403186217621984084a743a7617587a382a3a2738173a0738073507387a175a182a1a471a371 box27686_31_gram2871_run0_eq (box27686_31_gram2871_run32_eq)

def box27686_31_gram2871 : Tree 12 := .close 58 0x63b996b8b39898b69671637186217621984086b996b898b6827381732173807387a184a1967170519731862132a0984086b996b884a798b6617582738173807350739143904387a196715371a051403186217621984084a743a7617587a382a3a2738173a0738073507387a175a182a1a471a371
private theorem box27686_31_gram2871_checked : box27686_31_gram2871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2869_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2871_run (by decide +kernel)

def box27686_31_gram2869 : Tree 12 := .split 32 0x7621617576216175762161757621617576216175817387a19731762161a5827381732173a653765391439043635287a14031327043a787a35273a37143717031 1 10 (125664754436259) box27686_31_gram2870 box27686_31_gram2871
private theorem box27686_31_gram2869_checked : box27686_31_gram2869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2865_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2869_run box27686_31_gram2869_left_eq box27686_31_gram2869_right_eq box27686_31_gram2870_checked box27686_31_gram2871_checked

def box27686_31_gram2865 : Tree 12 := .split 6 0x5031537143a775a1a471a371 3 7 (51527598439919) box27686_31_gram2866 box27686_31_gram2869
private theorem box27686_31_gram2865_checked : box27686_31_gram2865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2864_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2865_run box27686_31_gram2865_left_eq box27686_31_gram2865_right_eq box27686_31_gram2866_checked box27686_31_gram2869_checked

private def box27686_31_gram2872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2864_right.bind (run row27686Orientation.signs 10 0x765363526152213032105273217375a1a4715371))).map Grid.toRows)
private def box27686_31_gram2872_run0 : Option (Grid 12) := box27686_31_gram2872_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2872_run0_eq : (box27686_31_gram2864_right.bind (run row27686Orientation.signs 10 0x765363526152213032105273217375a1a4715371)) = box27686_31_gram2872_run0 := by decide +kernel

private theorem box27686_31_gram2872_run : box27686_31_gram2864_right.bind (run row27686Orientation.signs 10 0x765363526152213032105273217375a1a4715371) = box27686_31_gram2872_run0 :=
  box27686_31_gram2872_run0_eq

private def box27686_31_gram2872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2872_run0 0 0 3 7 (51527598439919) false).map Grid.toRows)
private def box27686_31_gram2872_left : Option (Grid 12) := box27686_31_gram2872_leftRows.map Grid.ofRows
private theorem box27686_31_gram2872_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2872_run0 0 0 3 7 (51527598439919) false = box27686_31_gram2872_left := by decide +kernel

private def box27686_31_gram2872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2872_run0 0 0 3 7 (51527598439919) true).map Grid.toRows)
private def box27686_31_gram2872_right : Option (Grid 12) := box27686_31_gram2872_rightRows.map Grid.ofRows
private theorem box27686_31_gram2872_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2872_run0 0 0 3 7 (51527598439919) true = box27686_31_gram2872_right := by decide +kernel

private def box27686_31_gram2873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2872_left.bind (run row27686Orientation.signs 11 0xb79421739731321021739143321043a787a32173a371))).map Grid.toRows)
private def box27686_31_gram2873_run0 : Option (Grid 12) := box27686_31_gram2873_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2873_run0_eq : (box27686_31_gram2872_left.bind (run row27686Orientation.signs 11 0xb79421739731321021739143321043a787a32173a371)) = box27686_31_gram2873_run0 := by decide +kernel

private theorem box27686_31_gram2873_run : box27686_31_gram2872_left.bind (run row27686Orientation.signs 11 0xb79421739731321021739143321043a787a32173a371) = box27686_31_gram2873_run0 :=
  box27686_31_gram2873_run0_eq

private def box27686_31_gram2873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2873_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram2873_left : Option (Grid 12) := box27686_31_gram2873_leftRows.map Grid.ofRows
private theorem box27686_31_gram2873_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2873_run0 0 0 1 10 (125664754436259) false = box27686_31_gram2873_left := by decide +kernel

private def box27686_31_gram2873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2873_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram2873_right : Option (Grid 12) := box27686_31_gram2873_rightRows.map Grid.ofRows
private theorem box27686_31_gram2873_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2873_run0 0 0 1 10 (125664754436259) true = box27686_31_gram2873_right := by decide +kernel

private def box27686_31_gram2874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2873_left.bind (run row27686Orientation.signs 32 0x52b6b593b283b371b176b193b783b781b381b176b7856175b165b78185417621b586b1756175217387a185a184a1b781847186217621321084a7b1756175957482a38573a2735273817321739753914387a182a1537195417621321043a7617587a382738173217387a175a154a1a37176213210))).map Grid.toRows)
private def box27686_31_gram2874_run0 : Option (Grid 12) := box27686_31_gram2874_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2874_run0_eq : (box27686_31_gram2873_left.bind (run row27686Orientation.signs 32 0x52b6b593b283b371b176b193b783b781b381b176b7856175b165b78185417621b586b1756175217387a185a184a1b781847186217621321084a7b1756175957482a38573a2735273817321739753914387a182a1537195417621321043a7617587a382738173217387a175a154a1a37176213210)) = box27686_31_gram2874_run0 := by decide +kernel

private def box27686_31_gram2874_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2874_run0.bind (run row27686Orientation.signs 26 0x52b6b593b283b371b176b193b783b781b381b176b7856175b165b78185417621b586b1756175217387a185a184a1b78184718621))).map Grid.toRows)
private def box27686_31_gram2874_run32 : Option (Grid 12) := box27686_31_gram2874_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2874_run32_eq : (box27686_31_gram2874_run0.bind (run row27686Orientation.signs 26 0x52b6b593b283b371b176b193b783b781b381b176b7856175b165b78185417621b586b1756175217387a185a184a1b78184718621)) = box27686_31_gram2874_run32 := by decide +kernel

private theorem box27686_31_gram2874_run : box27686_31_gram2873_left.bind (run row27686Orientation.signs 58 0x52b6b593b283b371b176b193b783b781b381b176b7856175b165b78185417621b586b1756175217387a185a184a1b781847186217621321084a7b1756175957482a38573a2735273817321739753914387a182a1537195417621321043a7617587a382738173217387a175a154a1a37176213210) = box27686_31_gram2874_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x52b6b593b283b371b176b193b783b781b381b176b7856175b165b78185417621b586b1756175217387a185a184a1b781847186217621321084a7b1756175957482a38573a2735273817321739753914387a182a1537195417621321043a7617587a382738173217387a175a154a1a37176213210 box27686_31_gram2874_run0_eq (box27686_31_gram2874_run32_eq)

def box27686_31_gram2874 : Tree 12 := .close 58 0x52b6b593b283b371b176b193b783b781b381b176b7856175b165b78185417621b586b1756175217387a185a184a1b781847186217621321084a7b1756175957482a38573a2735273817321739753914387a182a1537195417621321043a7617587a382738173217387a175a154a1a37176213210
private theorem box27686_31_gram2874_checked : box27686_31_gram2874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2873_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2874_run (by decide +kernel)

private def box27686_31_gram2875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2873_right.bind (run row27686Orientation.signs 28 0x8173217387a132106175a97481732173973197539543914387a15371954153414031321043a787a38273217375a154a1a471a37176213210))).map Grid.toRows)
private def box27686_31_gram2875_run0 : Option (Grid 12) := box27686_31_gram2875_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2875_run0_eq : (box27686_31_gram2873_right.bind (run row27686Orientation.signs 28 0x8173217387a132106175a97481732173973197539543914387a15371954153414031321043a787a38273217375a154a1a471a37176213210)) = box27686_31_gram2875_run0 := by decide +kernel

private theorem box27686_31_gram2875_run : box27686_31_gram2873_right.bind (run row27686Orientation.signs 28 0x8173217387a132106175a97481732173973197539543914387a15371954153414031321043a787a38273217375a154a1a471a37176213210) = box27686_31_gram2875_run0 :=
  box27686_31_gram2875_run0_eq

private def box27686_31_gram2875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2875_run0 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2875_left : Option (Grid 12) := box27686_31_gram2875_leftRows.map Grid.ofRows
private theorem box27686_31_gram2875_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2875_run0 0 0 1 7 (-35863253350089) false = box27686_31_gram2875_left := by decide +kernel

private def box27686_31_gram2875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2875_run0 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2875_right : Option (Grid 12) := box27686_31_gram2875_rightRows.map Grid.ofRows
private theorem box27686_31_gram2875_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2875_run0 0 0 1 7 (-35863253350089) true = box27686_31_gram2875_right := by decide +kernel

private def box27686_31_gram2876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2875_left.bind (run row27686Orientation.signs 29 0x63b996b8b39898b6637596715371973186217621984084a7617587a382a380a3a27381732173a07380739143904375a1a471a371437170317621))).map Grid.toRows)
private def box27686_31_gram2876_run0 : Option (Grid 12) := box27686_31_gram2876_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2876_run0_eq : (box27686_31_gram2875_left.bind (run row27686Orientation.signs 29 0x63b996b8b39898b6637596715371973186217621984084a7617587a382a380a3a27381732173a07380739143904375a1a471a371437170317621)) = box27686_31_gram2876_run0 := by decide +kernel

private theorem box27686_31_gram2876_run : box27686_31_gram2875_left.bind (run row27686Orientation.signs 29 0x63b996b8b39898b6637596715371973186217621984084a7617587a382a380a3a27381732173a07380739143904375a1a471a371437170317621) = box27686_31_gram2876_run0 :=
  box27686_31_gram2876_run0_eq

def box27686_31_gram2876 : Tree 12 := .close 29 0x63b996b8b39898b6637596715371973186217621984084a7617587a382a380a3a27381732173a07380739143904375a1a471a371437170317621
private theorem box27686_31_gram2876_checked : box27686_31_gram2876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2875_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2876_run (by decide +kernel)

private def box27686_31_gram2877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2875_right.bind (run row27686Orientation.signs 32 0x6431649063b996b898b6b376967564756175b794b38490a3975360726052b781637153719541534197315031403186217621984084a743a76175a97487a382a390a380a3a2738273527381732173a07380735073975395439143a07287a175a1a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_31_gram2877_run0 : Option (Grid 12) := box27686_31_gram2877_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2877_run0_eq : (box27686_31_gram2875_right.bind (run row27686Orientation.signs 32 0x6431649063b996b898b6b376967564756175b794b38490a3975360726052b781637153719541534197315031403186217621984084a743a76175a97487a382a390a380a3a2738273527381732173a07380735073975395439143a07287a175a1a4715471a3715371437170317621)) = box27686_31_gram2877_run0 := by decide +kernel

private def box27686_31_gram2877_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2877_run0.bind (run row27686Orientation.signs 23 0x6431649063b996b898b6b376967564756175b794b38490a3975360726052b7816371537195415341973150314031))).map Grid.toRows)
private def box27686_31_gram2877_run32 : Option (Grid 12) := box27686_31_gram2877_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2877_run32_eq : (box27686_31_gram2877_run0.bind (run row27686Orientation.signs 23 0x6431649063b996b898b6b376967564756175b794b38490a3975360726052b7816371537195415341973150314031)) = box27686_31_gram2877_run32 := by decide +kernel

private theorem box27686_31_gram2877_run : box27686_31_gram2875_right.bind (run row27686Orientation.signs 55 0x6431649063b996b898b6b376967564756175b794b38490a3975360726052b781637153719541534197315031403186217621984084a743a76175a97487a382a390a380a3a2738273527381732173a07380735073975395439143a07287a175a1a4715471a3715371437170317621) = box27686_31_gram2877_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x6431649063b996b898b6b376967564756175b794b38490a3975360726052b781637153719541534197315031403186217621984084a743a76175a97487a382a390a380a3a2738273527381732173a07380735073975395439143a07287a175a1a4715471a3715371437170317621 box27686_31_gram2877_run0_eq (box27686_31_gram2877_run32_eq)

def box27686_31_gram2877 : Tree 12 := .close 55 0x6431649063b996b898b6b376967564756175b794b38490a3975360726052b781637153719541534197315031403186217621984084a743a76175a97487a382a390a380a3a2738273527381732173a07380735073975395439143a07287a175a1a4715471a3715371437170317621
private theorem box27686_31_gram2877_checked : box27686_31_gram2877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2875_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2877_run (by decide +kernel)

def box27686_31_gram2875 : Tree 12 := .split 28 0x8173217387a132106175a97481732173973197539543914387a15371954153414031321043a787a38273217375a154a1a471a37176213210 1 7 (-35863253350089) box27686_31_gram2876 box27686_31_gram2877
private theorem box27686_31_gram2875_checked : box27686_31_gram2875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2873_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2875_run box27686_31_gram2875_left_eq box27686_31_gram2875_right_eq box27686_31_gram2876_checked box27686_31_gram2877_checked

def box27686_31_gram2873 : Tree 12 := .split 11 0xb79421739731321021739143321043a787a32173a371 1 10 (125664754436259) box27686_31_gram2874 box27686_31_gram2875
private theorem box27686_31_gram2873_checked : box27686_31_gram2873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2872_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2873_run box27686_31_gram2873_left_eq box27686_31_gram2873_right_eq box27686_31_gram2874_checked box27686_31_gram2875_checked

private def box27686_31_gram2878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2872_right.bind (run row27686Orientation.signs 17 0x21733210b79482732173914397314031321043a787a321739143a371437170313210))).map Grid.toRows)
private def box27686_31_gram2878_run0 : Option (Grid 12) := box27686_31_gram2878_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2878_run0_eq : (box27686_31_gram2872_right.bind (run row27686Orientation.signs 17 0x21733210b79482732173914397314031321043a787a321739143a371437170313210)) = box27686_31_gram2878_run0 := by decide +kernel

private theorem box27686_31_gram2878_run : box27686_31_gram2872_right.bind (run row27686Orientation.signs 17 0x21733210b79482732173914397314031321043a787a321739143a371437170313210) = box27686_31_gram2878_run0 :=
  box27686_31_gram2878_run0_eq

private def box27686_31_gram2878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2878_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram2878_left : Option (Grid 12) := box27686_31_gram2878_leftRows.map Grid.ofRows
private theorem box27686_31_gram2878_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2878_run0 0 0 1 10 (125664754436259) false = box27686_31_gram2878_left := by decide +kernel

private def box27686_31_gram2878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2878_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram2878_right : Option (Grid 12) := box27686_31_gram2878_rightRows.map Grid.ofRows
private theorem box27686_31_gram2878_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2878_run0 0 0 1 10 (125664754436259) true = box27686_31_gram2878_right := by decide +kernel

private def box27686_31_gram2879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2878_left.bind (run row27686Orientation.signs 32 0x715252b6b593b283b371954191b8b176b193b781b3819840b176b785b1756175b1658573807387a184a1b78185417621b58682738173217387a185a184a1847185418621321084a7b1756175827352738173217387a182a1b781537176213210617587a38173217387a175a154a1a471a37176213210))).map Grid.toRows)
private def box27686_31_gram2879_run0 : Option (Grid 12) := box27686_31_gram2879_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2879_run0_eq : (box27686_31_gram2878_left.bind (run row27686Orientation.signs 32 0x715252b6b593b283b371954191b8b176b193b781b3819840b176b785b1756175b1658573807387a184a1b78185417621b58682738173217387a185a184a1847185418621321084a7b1756175827352738173217387a182a1b781537176213210617587a38173217387a175a154a1a471a37176213210)) = box27686_31_gram2879_run0 := by decide +kernel

private def box27686_31_gram2879_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2879_run0.bind (run row27686Orientation.signs 27 0x715252b6b593b283b371954191b8b176b193b781b3819840b176b785b1756175b1658573807387a184a1b78185417621b58682738173))).map Grid.toRows)
private def box27686_31_gram2879_run32 : Option (Grid 12) := box27686_31_gram2879_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2879_run32_eq : (box27686_31_gram2879_run0.bind (run row27686Orientation.signs 27 0x715252b6b593b283b371954191b8b176b193b781b3819840b176b785b1756175b1658573807387a184a1b78185417621b58682738173)) = box27686_31_gram2879_run32 := by decide +kernel

private theorem box27686_31_gram2879_run : box27686_31_gram2878_left.bind (run row27686Orientation.signs 59 0x715252b6b593b283b371954191b8b176b193b781b3819840b176b785b1756175b1658573807387a184a1b78185417621b58682738173217387a185a184a1847185418621321084a7b1756175827352738173217387a182a1b781537176213210617587a38173217387a175a154a1a471a37176213210) = box27686_31_gram2879_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x715252b6b593b283b371954191b8b176b193b781b3819840b176b785b1756175b1658573807387a184a1b78185417621b58682738173217387a185a184a1847185418621321084a7b1756175827352738173217387a182a1b781537176213210617587a38173217387a175a154a1a471a37176213210 box27686_31_gram2879_run0_eq (box27686_31_gram2879_run32_eq)

def box27686_31_gram2879 : Tree 12 := .close 59 0x715252b6b593b283b371954191b8b176b193b781b3819840b176b785b1756175b1658573807387a184a1b78185417621b58682738173217387a185a184a1847185418621321084a7b1756175827352738173217387a182a1b781537176213210617587a38173217387a175a154a1a471a37176213210
private theorem box27686_31_gram2879_checked : box27686_31_gram2879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2878_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2879_run (by decide +kernel)

private def box27686_31_gram2880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2878_right.bind (run row27686Orientation.signs 31 0xb38484718621984084a78173807387a16175817387a17621a940321043a76175a974957487a382a3a27381732173a07387a175a154a182a1a37176213210))).map Grid.toRows)
private def box27686_31_gram2880_run0 : Option (Grid 12) := box27686_31_gram2880_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2880_run0_eq : (box27686_31_gram2878_right.bind (run row27686Orientation.signs 31 0xb38484718621984084a78173807387a16175817387a17621a940321043a76175a974957487a382a3a27381732173a07387a175a154a182a1a37176213210)) = box27686_31_gram2880_run0 := by decide +kernel

private theorem box27686_31_gram2880_run : box27686_31_gram2878_right.bind (run row27686Orientation.signs 31 0xb38484718621984084a78173807387a16175817387a17621a940321043a76175a974957487a382a3a27381732173a07387a175a154a182a1a37176213210) = box27686_31_gram2880_run0 :=
  box27686_31_gram2880_run0_eq

private def box27686_31_gram2880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2880_run0 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2880_left : Option (Grid 12) := box27686_31_gram2880_leftRows.map Grid.ofRows
private theorem box27686_31_gram2880_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2880_run0 0 0 1 7 (-35863253350089) false = box27686_31_gram2880_left := by decide +kernel

private def box27686_31_gram2880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2880_run0 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2880_right : Option (Grid 12) := box27686_31_gram2880_rightRows.map Grid.ofRows
private theorem box27686_31_gram2880_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2880_run0 0 0 1 7 (-35863253350089) true = box27686_31_gram2880_right := by decide +kernel

private def box27686_31_gram2881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2880_left.bind (run row27686Orientation.signs 32 0x81b991b898b6b1766175b1938173b7819671973186217621984084a76175b384b18487a382a380a3b193a27381732173a07380739143904375a184a1a4718471a371437170317621))).map Grid.toRows)
private def box27686_31_gram2881_run0 : Option (Grid 12) := box27686_31_gram2881_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2881_run0_eq : (box27686_31_gram2880_left.bind (run row27686Orientation.signs 32 0x81b991b898b6b1766175b1938173b7819671973186217621984084a76175b384b18487a382a380a3b193a27381732173a07380739143904375a184a1a4718471a371437170317621)) = box27686_31_gram2881_run0 := by decide +kernel

private def box27686_31_gram2881_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2881_run0.bind (run row27686Orientation.signs 4 0x81b991b898b6b176))).map Grid.toRows)
private def box27686_31_gram2881_run32 : Option (Grid 12) := box27686_31_gram2881_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2881_run32_eq : (box27686_31_gram2881_run0.bind (run row27686Orientation.signs 4 0x81b991b898b6b176)) = box27686_31_gram2881_run32 := by decide +kernel

private theorem box27686_31_gram2881_run : box27686_31_gram2880_left.bind (run row27686Orientation.signs 36 0x81b991b898b6b1766175b1938173b7819671973186217621984084a76175b384b18487a382a380a3b193a27381732173a07380739143904375a184a1a4718471a371437170317621) = box27686_31_gram2881_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x81b991b898b6b1766175b1938173b7819671973186217621984084a76175b384b18487a382a380a3b193a27381732173a07380739143904375a184a1a4718471a371437170317621 box27686_31_gram2881_run0_eq (box27686_31_gram2881_run32_eq)

def box27686_31_gram2881 : Tree 12 := .close 36 0x81b991b898b6b1766175b1938173b7819671973186217621984084a76175b384b18487a382a380a3b193a27381732173a07380739143904375a184a1a4718471a371437170317621
private theorem box27686_31_gram2881_checked : box27686_31_gram2881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2880_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2881_run (by decide +kernel)

private def box27686_31_gram2882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2880_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3769675b3849753b7816371537195415341973186217621984096b884a743a798b69675b1756175b18487a382a390a380a3a27381732173a0738073975395439143a07287a175a184a1b781a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_31_gram2882_run0 : Option (Grid 12) := box27686_31_gram2882_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2882_run0_eq : (box27686_31_gram2880_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3769675b3849753b7816371537195415341973186217621984096b884a743a798b69675b1756175b18487a382a390a380a3a27381732173a0738073975395439143a07287a175a184a1b781a4715471a3715371437170317621)) = box27686_31_gram2882_run0 := by decide +kernel

private def box27686_31_gram2882_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2882_run0.bind (run row27686Orientation.signs 16 0x63b996b898b6b3769675b3849753b78163715371954153419731862176219840))).map Grid.toRows)
private def box27686_31_gram2882_run32 : Option (Grid 12) := box27686_31_gram2882_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2882_run32_eq : (box27686_31_gram2882_run0.bind (run row27686Orientation.signs 16 0x63b996b898b6b3769675b3849753b78163715371954153419731862176219840)) = box27686_31_gram2882_run32 := by decide +kernel

private theorem box27686_31_gram2882_run : box27686_31_gram2880_right.bind (run row27686Orientation.signs 48 0x63b996b898b6b3769675b3849753b7816371537195415341973186217621984096b884a743a798b69675b1756175b18487a382a390a380a3a27381732173a0738073975395439143a07287a175a184a1b781a4715471a3715371437170317621) = box27686_31_gram2882_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x63b996b898b6b3769675b3849753b7816371537195415341973186217621984096b884a743a798b69675b1756175b18487a382a390a380a3a27381732173a0738073975395439143a07287a175a184a1b781a4715471a3715371437170317621 box27686_31_gram2882_run0_eq (box27686_31_gram2882_run32_eq)

def box27686_31_gram2882 : Tree 12 := .close 48 0x63b996b898b6b3769675b3849753b7816371537195415341973186217621984096b884a743a798b69675b1756175b18487a382a390a380a3a27381732173a0738073975395439143a07287a175a184a1b781a4715471a3715371437170317621
private theorem box27686_31_gram2882_checked : box27686_31_gram2882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2880_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2882_run (by decide +kernel)

def box27686_31_gram2880 : Tree 12 := .split 31 0xb38484718621984084a78173807387a16175817387a17621a940321043a76175a974957487a382a3a27381732173a07387a175a154a182a1a37176213210 1 7 (-35863253350089) box27686_31_gram2881 box27686_31_gram2882
private theorem box27686_31_gram2880_checked : box27686_31_gram2880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2878_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2880_run box27686_31_gram2880_left_eq box27686_31_gram2880_right_eq box27686_31_gram2881_checked box27686_31_gram2882_checked

def box27686_31_gram2878 : Tree 12 := .split 17 0x21733210b79482732173914397314031321043a787a321739143a371437170313210 1 10 (125664754436259) box27686_31_gram2879 box27686_31_gram2880
private theorem box27686_31_gram2878_checked : box27686_31_gram2878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2872_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2878_run box27686_31_gram2878_left_eq box27686_31_gram2878_right_eq box27686_31_gram2879_checked box27686_31_gram2880_checked

def box27686_31_gram2872 : Tree 12 := .split 10 0x765363526152213032105273217375a1a4715371 3 7 (51527598439919) box27686_31_gram2873 box27686_31_gram2878
private theorem box27686_31_gram2872_checked : box27686_31_gram2872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2864_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2872_run box27686_31_gram2872_left_eq box27686_31_gram2872_right_eq box27686_31_gram2873_checked box27686_31_gram2878_checked

def box27686_31_gram2864 : Tree 12 := .split 3 0x637275a13210 1 7 (-41300402572187) box27686_31_gram2865 box27686_31_gram2872
theorem box27686_31_gram2864_checked : box27686_31_gram2864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2863_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2864_run box27686_31_gram2864_left_eq box27686_31_gram2864_right_eq box27686_31_gram2865_checked box27686_31_gram2872_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
