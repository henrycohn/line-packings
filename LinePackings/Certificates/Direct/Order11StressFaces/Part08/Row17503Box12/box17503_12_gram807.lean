module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram806_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_12_gram807_run0 : Option (Grid 11) := box17503_12_gram807_run0Rows.map Grid.ofRows
private theorem box17503_12_gram807_run0_eq : (box17503_12_gram806_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_12_gram807_run0 := by decide +kernel

private theorem box17503_12_gram807_run : box17503_12_gram806_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_12_gram807_run0 :=
  box17503_12_gram807_run0_eq

private def box17503_12_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram807_run0 0 0 8 10 (-174951694146126) false).map Grid.toRows)
private def box17503_12_gram807_left : Option (Grid 11) := box17503_12_gram807_leftRows.map Grid.ofRows
private theorem box17503_12_gram807_left_eq : splitChild? row17503Orientation.signs box17503_12_gram807_run0 0 0 8 10 (-174951694146126) false = box17503_12_gram807_left := by decide +kernel

private def box17503_12_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram807_run0 0 0 8 10 (-174951694146126) true).map Grid.toRows)
private def box17503_12_gram807_right : Option (Grid 11) := box17503_12_gram807_rightRows.map Grid.ofRows
private theorem box17503_12_gram807_right_eq : splitChild? row17503Orientation.signs box17503_12_gram807_run0 0 0 8 10 (-174951694146126) true = box17503_12_gram807_right := by decide +kernel

private def box17503_12_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram807_left.bind (run row17503Orientation.signs 8 0xa3856194903164a993a8a371a94195a891a8718387a1))).map Grid.toRows)
private def box17503_12_gram808_run0 : Option (Grid 11) := box17503_12_gram808_run0Rows.map Grid.ofRows
private theorem box17503_12_gram808_run0_eq : (box17503_12_gram807_left.bind (run row17503Orientation.signs 8 0xa3856194903164a993a8a371a94195a891a8718387a1)) = box17503_12_gram808_run0 := by decide +kernel

private def box17503_12_gram808_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram808_run0.bind (run row17503Orientation.signs 3 0xa38561949031))).map Grid.toRows)
private def box17503_12_gram808_run8 : Option (Grid 11) := box17503_12_gram808_run8Rows.map Grid.ofRows
private theorem box17503_12_gram808_run8_eq : (box17503_12_gram808_run0.bind (run row17503Orientation.signs 3 0xa38561949031)) = box17503_12_gram808_run8 := by decide +kernel

private theorem box17503_12_gram808_run : box17503_12_gram807_left.bind (run row17503Orientation.signs 11 0xa3856194903164a993a8a371a94195a891a8718387a1) = box17503_12_gram808_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa3856194903164a993a8a371a94195a891a8718387a1 box17503_12_gram808_run0_eq (box17503_12_gram808_run8_eq)

private def box17503_12_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram808_run8 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram808_left : Option (Grid 11) := box17503_12_gram808_leftRows.map Grid.ofRows
private theorem box17503_12_gram808_left_eq : splitChild? row17503Orientation.signs box17503_12_gram808_run8 0 0 1 8 (127412003606019) false = box17503_12_gram808_left := by decide +kernel

private def box17503_12_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram808_run8 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram808_right : Option (Grid 11) := box17503_12_gram808_rightRows.map Grid.ofRows
private theorem box17503_12_gram808_right_eq : splitChild? row17503Orientation.signs box17503_12_gram808_run8 0 0 1 8 (127412003606019) true = box17503_12_gram808_right := by decide +kernel

private def box17503_12_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram808_left.bind (run row17503Orientation.signs 7 0x64a9a980a098a081908140818031))).map Grid.toRows)
private def box17503_12_gram809_run0 : Option (Grid 11) := box17503_12_gram809_run0Rows.map Grid.ofRows
private theorem box17503_12_gram809_run0_eq : (box17503_12_gram808_left.bind (run row17503Orientation.signs 7 0x64a9a980a098a081908140818031)) = box17503_12_gram809_run0 := by decide +kernel

private theorem box17503_12_gram809_run : box17503_12_gram808_left.bind (run row17503Orientation.signs 7 0x64a9a980a098a081908140818031) = box17503_12_gram809_run0 :=
  box17503_12_gram809_run0_eq

private def box17503_12_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram809_run0 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram809_left : Option (Grid 11) := box17503_12_gram809_leftRows.map Grid.ofRows
private theorem box17503_12_gram809_left_eq : splitChild? row17503Orientation.signs box17503_12_gram809_run0 0 0 1 10 (112815980040712) false = box17503_12_gram809_left := by decide +kernel

private def box17503_12_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram809_run0 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram809_right : Option (Grid 11) := box17503_12_gram809_rightRows.map Grid.ofRows
private theorem box17503_12_gram809_right_eq : splitChild? row17503Orientation.signs box17503_12_gram809_run0 0 0 1 10 (112815980040712) true = box17503_12_gram809_right := by decide +kernel

private def box17503_12_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram809_left.bind (run row17503Orientation.signs 8 0x312032a82187729682a5a385a285824392a1a2717261218082404210321053a872964296a385619492a1218064a961a953a8438121a0a98097a184a1a041))).map Grid.toRows)
private def box17503_12_gram810_run0 : Option (Grid 11) := box17503_12_gram810_run0Rows.map Grid.ofRows
private theorem box17503_12_gram810_run0_eq : (box17503_12_gram809_left.bind (run row17503Orientation.signs 8 0x312032a82187729682a5a385a285824392a1a2717261218082404210321053a872964296a385619492a1218064a961a953a8438121a0a98097a184a1a041)) = box17503_12_gram810_run0 := by decide +kernel

private def box17503_12_gram810_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram810_run0.bind (run row17503Orientation.signs 8 0x312032a82187729682a5a385a285824392a1a2717261218082404210321053a872964296a385619492a1218064a9))).map Grid.toRows)
private def box17503_12_gram810_run8 : Option (Grid 11) := box17503_12_gram810_run8Rows.map Grid.ofRows
private theorem box17503_12_gram810_run8_eq : (box17503_12_gram810_run0.bind (run row17503Orientation.signs 8 0x312032a82187729682a5a385a285824392a1a2717261218082404210321053a872964296a385619492a1218064a9)) = box17503_12_gram810_run8 := by decide +kernel

private def box17503_12_gram810_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram810_run8.bind (run row17503Orientation.signs 8 0x312032a82187729682a5a385a285824392a1a27172612180824042103210))).map Grid.toRows)
private def box17503_12_gram810_run16 : Option (Grid 11) := box17503_12_gram810_run16Rows.map Grid.ofRows
private theorem box17503_12_gram810_run16_eq : (box17503_12_gram810_run8.bind (run row17503Orientation.signs 8 0x312032a82187729682a5a385a285824392a1a27172612180824042103210)) = box17503_12_gram810_run16 := by decide +kernel

private def box17503_12_gram810_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram810_run16.bind (run row17503Orientation.signs 7 0x312032a82187729682a5a385a285))).map Grid.toRows)
private def box17503_12_gram810_run24 : Option (Grid 11) := box17503_12_gram810_run24Rows.map Grid.ofRows
private theorem box17503_12_gram810_run24_eq : (box17503_12_gram810_run16.bind (run row17503Orientation.signs 7 0x312032a82187729682a5a385a285)) = box17503_12_gram810_run24 := by decide +kernel

private theorem box17503_12_gram810_run : box17503_12_gram809_left.bind (run row17503Orientation.signs 31 0x312032a82187729682a5a385a285824392a1a2717261218082404210321053a872964296a385619492a1218064a961a953a8438121a0a98097a184a1a041) = box17503_12_gram810_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x312032a82187729682a5a385a285824392a1a2717261218082404210321053a872964296a385619492a1218064a961a953a8438121a0a98097a184a1a041 box17503_12_gram810_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x312032a82187729682a5a385a285824392a1a2717261218082404210321053a872964296a385619492a1218064a9 box17503_12_gram810_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a82187729682a5a385a285824392a1a27172612180824042103210 box17503_12_gram810_run16_eq (box17503_12_gram810_run24_eq)))

def box17503_12_gram810 : Tree 11 := .close 31 0x312032a82187729682a5a385a285824392a1a2717261218082404210321053a872964296a385619492a1218064a961a953a8438121a0a98097a184a1a041
private theorem box17503_12_gram810_checked : box17503_12_gram810.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram809_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram810_run (by decide +kernel)

private def box17503_12_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram809_right.bind (run row17503Orientation.signs 8 0x21a5517275a1a2717261218061a95198619495a39381a371a94121a075a853a891a891a4718387a1a081a371))).map Grid.toRows)
private def box17503_12_gram811_run0 : Option (Grid 11) := box17503_12_gram811_run0Rows.map Grid.ofRows
private theorem box17503_12_gram811_run0_eq : (box17503_12_gram809_right.bind (run row17503Orientation.signs 8 0x21a5517275a1a2717261218061a95198619495a39381a371a94121a075a853a891a891a4718387a1a081a371)) = box17503_12_gram811_run0 := by decide +kernel

private def box17503_12_gram811_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram811_run0.bind (run row17503Orientation.signs 8 0x21a5517275a1a2717261218061a95198619495a39381a371a94121a0))).map Grid.toRows)
private def box17503_12_gram811_run8 : Option (Grid 11) := box17503_12_gram811_run8Rows.map Grid.ofRows
private theorem box17503_12_gram811_run8_eq : (box17503_12_gram811_run0.bind (run row17503Orientation.signs 8 0x21a5517275a1a2717261218061a95198619495a39381a371a94121a0)) = box17503_12_gram811_run8 := by decide +kernel

private def box17503_12_gram811_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram811_run8.bind (run row17503Orientation.signs 6 0x21a5517275a1a27172612180))).map Grid.toRows)
private def box17503_12_gram811_run16 : Option (Grid 11) := box17503_12_gram811_run16Rows.map Grid.ofRows
private theorem box17503_12_gram811_run16_eq : (box17503_12_gram811_run8.bind (run row17503Orientation.signs 6 0x21a5517275a1a27172612180)) = box17503_12_gram811_run16 := by decide +kernel

private theorem box17503_12_gram811_run : box17503_12_gram809_right.bind (run row17503Orientation.signs 22 0x21a5517275a1a2717261218061a95198619495a39381a371a94121a075a853a891a891a4718387a1a081a371) = box17503_12_gram811_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x21a5517275a1a2717261218061a95198619495a39381a371a94121a075a853a891a891a4718387a1a081a371 box17503_12_gram811_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x21a5517275a1a2717261218061a95198619495a39381a371a94121a0 box17503_12_gram811_run8_eq (box17503_12_gram811_run16_eq))

def box17503_12_gram811 : Tree 11 := .close 22 0x21a5517275a1a2717261218061a95198619495a39381a371a94121a075a853a891a891a4718387a1a081a371
private theorem box17503_12_gram811_checked : box17503_12_gram811.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram809_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram811_run (by decide +kernel)

def box17503_12_gram809 : Tree 11 := .split 7 0x64a9a980a098a081908140818031 1 10 (112815980040712) box17503_12_gram810 box17503_12_gram811
private theorem box17503_12_gram809_checked : box17503_12_gram809.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram808_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram809_run box17503_12_gram809_left_eq box17503_12_gram809_right_eq box17503_12_gram810_checked box17503_12_gram811_checked

private def box17503_12_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram808_right.bind (run row17503Orientation.signs 8 0x2096927660949062605297a165a164a192a172a160a14081a671a2717261a251a03190314031218081a961a9a39851987296a194508495a354a397a154a192a18491a39143919381a671a9419341403121a061a953a891a851a8a398a098a6979783718387a1a98193814381a08190818031))).map Grid.toRows)
private def box17503_12_gram812_run0 : Option (Grid 11) := box17503_12_gram812_run0Rows.map Grid.ofRows
private theorem box17503_12_gram812_run0_eq : (box17503_12_gram808_right.bind (run row17503Orientation.signs 8 0x2096927660949062605297a165a164a192a172a160a14081a671a2717261a251a03190314031218081a961a9a39851987296a194508495a354a397a154a192a18491a39143919381a671a9419341403121a061a953a891a851a8a398a098a6979783718387a1a98193814381a08190818031)) = box17503_12_gram812_run0 := by decide +kernel

private def box17503_12_gram812_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram812_run0.bind (run row17503Orientation.signs 8 0x2096927660949062605297a165a164a192a172a160a14081a671a2717261a251a03190314031218081a961a9a39851987296a194508495a354a397a154a192a18491a39143919381a671a9419341403121a061a953a891a851a8a398a098a6979783))).map Grid.toRows)
private def box17503_12_gram812_run8 : Option (Grid 11) := box17503_12_gram812_run8Rows.map Grid.ofRows
private theorem box17503_12_gram812_run8_eq : (box17503_12_gram812_run0.bind (run row17503Orientation.signs 8 0x2096927660949062605297a165a164a192a172a160a14081a671a2717261a251a03190314031218081a961a9a39851987296a194508495a354a397a154a192a18491a39143919381a671a9419341403121a061a953a891a851a8a398a098a6979783)) = box17503_12_gram812_run8 := by decide +kernel

private def box17503_12_gram812_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram812_run8.bind (run row17503Orientation.signs 8 0x2096927660949062605297a165a164a192a172a160a14081a671a2717261a251a03190314031218081a961a9a39851987296a194508495a354a397a154a192a18491a39143919381a671a9419341403121a0))).map Grid.toRows)
private def box17503_12_gram812_run16 : Option (Grid 11) := box17503_12_gram812_run16Rows.map Grid.ofRows
private theorem box17503_12_gram812_run16_eq : (box17503_12_gram812_run8.bind (run row17503Orientation.signs 8 0x2096927660949062605297a165a164a192a172a160a14081a671a2717261a251a03190314031218081a961a9a39851987296a194508495a354a397a154a192a18491a39143919381a671a9419341403121a0)) = box17503_12_gram812_run16 := by decide +kernel

private def box17503_12_gram812_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram812_run16.bind (run row17503Orientation.signs 8 0x2096927660949062605297a165a164a192a172a160a14081a671a2717261a251a03190314031218081a961a9a39851987296a194508495a354a397a154a192a18491))).map Grid.toRows)
private def box17503_12_gram812_run24 : Option (Grid 11) := box17503_12_gram812_run24Rows.map Grid.ofRows
private theorem box17503_12_gram812_run24_eq : (box17503_12_gram812_run16.bind (run row17503Orientation.signs 8 0x2096927660949062605297a165a164a192a172a160a14081a671a2717261a251a03190314031218081a961a9a39851987296a194508495a354a397a154a192a18491)) = box17503_12_gram812_run24 := by decide +kernel

private def box17503_12_gram812_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram812_run24.bind (run row17503Orientation.signs 8 0x2096927660949062605297a165a164a192a172a160a14081a671a2717261a251a03190314031218081a961a9a39851987296))).map Grid.toRows)
private def box17503_12_gram812_run32 : Option (Grid 11) := box17503_12_gram812_run32Rows.map Grid.ofRows
private theorem box17503_12_gram812_run32_eq : (box17503_12_gram812_run24.bind (run row17503Orientation.signs 8 0x2096927660949062605297a165a164a192a172a160a14081a671a2717261a251a03190314031218081a961a9a39851987296)) = box17503_12_gram812_run32 := by decide +kernel

private def box17503_12_gram812_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram812_run32.bind (run row17503Orientation.signs 8 0x2096927660949062605297a165a164a192a172a160a14081a671a2717261a251a031))).map Grid.toRows)
private def box17503_12_gram812_run40 : Option (Grid 11) := box17503_12_gram812_run40Rows.map Grid.ofRows
private theorem box17503_12_gram812_run40_eq : (box17503_12_gram812_run32.bind (run row17503Orientation.signs 8 0x2096927660949062605297a165a164a192a172a160a14081a671a2717261a251a031)) = box17503_12_gram812_run40 := by decide +kernel

private def box17503_12_gram812_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram812_run40.bind (run row17503Orientation.signs 8 0x2096927660949062605297a165a164a192a1))).map Grid.toRows)
private def box17503_12_gram812_run48 : Option (Grid 11) := box17503_12_gram812_run48Rows.map Grid.ofRows
private theorem box17503_12_gram812_run48_eq : (box17503_12_gram812_run40.bind (run row17503Orientation.signs 8 0x2096927660949062605297a165a164a192a1)) = box17503_12_gram812_run48 := by decide +kernel

private def box17503_12_gram812_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram812_run48.bind (run row17503Orientation.signs 1 0x2096))).map Grid.toRows)
private def box17503_12_gram812_run56 : Option (Grid 11) := box17503_12_gram812_run56Rows.map Grid.ofRows
private theorem box17503_12_gram812_run56_eq : (box17503_12_gram812_run48.bind (run row17503Orientation.signs 1 0x2096)) = box17503_12_gram812_run56 := by decide +kernel

private theorem box17503_12_gram812_run : box17503_12_gram808_right.bind (run row17503Orientation.signs 57 0x2096927660949062605297a165a164a192a172a160a14081a671a2717261a251a03190314031218081a961a9a39851987296a194508495a354a397a154a192a18491a39143919381a671a9419341403121a061a953a891a851a8a398a098a6979783718387a1a98193814381a08190818031) = box17503_12_gram812_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x2096927660949062605297a165a164a192a172a160a14081a671a2717261a251a03190314031218081a961a9a39851987296a194508495a354a397a154a192a18491a39143919381a671a9419341403121a061a953a891a851a8a398a098a6979783718387a1a98193814381a08190818031 box17503_12_gram812_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x2096927660949062605297a165a164a192a172a160a14081a671a2717261a251a03190314031218081a961a9a39851987296a194508495a354a397a154a192a18491a39143919381a671a9419341403121a061a953a891a851a8a398a098a6979783 box17503_12_gram812_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x2096927660949062605297a165a164a192a172a160a14081a671a2717261a251a03190314031218081a961a9a39851987296a194508495a354a397a154a192a18491a39143919381a671a9419341403121a0 box17503_12_gram812_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x2096927660949062605297a165a164a192a172a160a14081a671a2717261a251a03190314031218081a961a9a39851987296a194508495a354a397a154a192a18491 box17503_12_gram812_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x2096927660949062605297a165a164a192a172a160a14081a671a2717261a251a03190314031218081a961a9a39851987296 box17503_12_gram812_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x2096927660949062605297a165a164a192a172a160a14081a671a2717261a251a031 box17503_12_gram812_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x2096927660949062605297a165a164a192a1 box17503_12_gram812_run48_eq (box17503_12_gram812_run56_eq)))))))

def box17503_12_gram812 : Tree 11 := .close 57 0x2096927660949062605297a165a164a192a172a160a14081a671a2717261a251a03190314031218081a961a9a39851987296a194508495a354a397a154a192a18491a39143919381a671a9419341403121a061a953a891a851a8a398a098a6979783718387a1a98193814381a08190818031
private theorem box17503_12_gram812_checked : box17503_12_gram812.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram808_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram812_run (by decide +kernel)

def box17503_12_gram808 : Tree 11 := .split 11 0xa3856194903164a993a8a371a94195a891a8718387a1 1 8 (127412003606019) box17503_12_gram809 box17503_12_gram812
private theorem box17503_12_gram808_checked : box17503_12_gram808.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram807_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram808_run box17503_12_gram808_left_eq box17503_12_gram808_right_eq box17503_12_gram809_checked box17503_12_gram812_checked

private def box17503_12_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram807_right.bind (run row17503Orientation.signs 4 0x82a5a28591a882a5))).map Grid.toRows)
private def box17503_12_gram813_run0 : Option (Grid 11) := box17503_12_gram813_run0Rows.map Grid.ofRows
private theorem box17503_12_gram813_run0_eq : (box17503_12_gram807_right.bind (run row17503Orientation.signs 4 0x82a5a28591a882a5)) = box17503_12_gram813_run0 := by decide +kernel

private theorem box17503_12_gram813_run : box17503_12_gram807_right.bind (run row17503Orientation.signs 4 0x82a5a28591a882a5) = box17503_12_gram813_run0 :=
  box17503_12_gram813_run0_eq

private def box17503_12_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram813_run0 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram813_left : Option (Grid 11) := box17503_12_gram813_leftRows.map Grid.ofRows
private theorem box17503_12_gram813_left_eq : splitChild? row17503Orientation.signs box17503_12_gram813_run0 0 0 1 8 (127412003606019) false = box17503_12_gram813_left := by decide +kernel

private def box17503_12_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram813_run0 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram813_right : Option (Grid 11) := box17503_12_gram813_rightRows.map Grid.ofRows
private theorem box17503_12_gram813_right_eq : splitChild? row17503Orientation.signs box17503_12_gram813_run0 0 0 1 8 (127412003606019) true = box17503_12_gram813_right := by decide +kernel

private def box17503_12_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram813_left.bind (run row17503Orientation.signs 5 0xa0419041a08140818031))).map Grid.toRows)
private def box17503_12_gram814_run0 : Option (Grid 11) := box17503_12_gram814_run0Rows.map Grid.ofRows
private theorem box17503_12_gram814_run0_eq : (box17503_12_gram813_left.bind (run row17503Orientation.signs 5 0xa0419041a08140818031)) = box17503_12_gram814_run0 := by decide +kernel

private theorem box17503_12_gram814_run : box17503_12_gram813_left.bind (run row17503Orientation.signs 5 0xa0419041a08140818031) = box17503_12_gram814_run0 :=
  box17503_12_gram814_run0_eq

private def box17503_12_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram814_run0 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram814_left : Option (Grid 11) := box17503_12_gram814_leftRows.map Grid.ofRows
private theorem box17503_12_gram814_left_eq : splitChild? row17503Orientation.signs box17503_12_gram814_run0 0 0 1 10 (112815980040712) false = box17503_12_gram814_left := by decide +kernel

private def box17503_12_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram814_run0 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram814_right : Option (Grid 11) := box17503_12_gram814_rightRows.map Grid.ofRows
private theorem box17503_12_gram814_right_eq : splitChild? row17503Orientation.signs box17503_12_gram814_run0 0 0 1 10 (112815980040712) true = box17503_12_gram814_right := by decide +kernel

private def box17503_12_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram814_left.bind (run row17503Orientation.signs 5 0xa385438190a1a981a041))).map Grid.toRows)
private def box17503_12_gram815_run0 : Option (Grid 11) := box17503_12_gram815_run0Rows.map Grid.ofRows
private theorem box17503_12_gram815_run0_eq : (box17503_12_gram814_left.bind (run row17503Orientation.signs 5 0xa385438190a1a981a041)) = box17503_12_gram815_run0 := by decide +kernel

private theorem box17503_12_gram815_run : box17503_12_gram814_left.bind (run row17503Orientation.signs 5 0xa385438190a1a981a041) = box17503_12_gram815_run0 :=
  box17503_12_gram815_run0_eq

private def box17503_12_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram815_run0 0 0 8 10 (-162524551325044) false).map Grid.toRows)
private def box17503_12_gram815_left : Option (Grid 11) := box17503_12_gram815_leftRows.map Grid.ofRows
private theorem box17503_12_gram815_left_eq : splitChild? row17503Orientation.signs box17503_12_gram815_run0 0 0 8 10 (-162524551325044) false = box17503_12_gram815_left := by decide +kernel

private def box17503_12_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram815_run0 0 0 8 10 (-162524551325044) true).map Grid.toRows)
private def box17503_12_gram815_right : Option (Grid 11) := box17503_12_gram815_rightRows.map Grid.ofRows
private theorem box17503_12_gram815_right_eq : splitChild? row17503Orientation.signs box17503_12_gram815_run0 0 0 8 10 (-162524551325044) true = box17503_12_gram815_right := by decide +kernel

private def box17503_12_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram815_left.bind (run row17503Orientation.signs 8 0xa38553a8a38553a8748387a184a1a381))).map Grid.toRows)
private def box17503_12_gram816_run0 : Option (Grid 11) := box17503_12_gram816_run0Rows.map Grid.ofRows
private theorem box17503_12_gram816_run0_eq : (box17503_12_gram815_left.bind (run row17503Orientation.signs 8 0xa38553a8a38553a8748387a184a1a381)) = box17503_12_gram816_run0 := by decide +kernel

private theorem box17503_12_gram816_run : box17503_12_gram815_left.bind (run row17503Orientation.signs 8 0xa38553a8a38553a8748387a184a1a381) = box17503_12_gram816_run0 :=
  box17503_12_gram816_run0_eq

private def box17503_12_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram816_run0 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram816_left : Option (Grid 11) := box17503_12_gram816_leftRows.map Grid.ofRows
private theorem box17503_12_gram816_left_eq : splitChild? row17503Orientation.signs box17503_12_gram816_run0 0 0 1 8 (115346340908974) false = box17503_12_gram816_left := by decide +kernel

private def box17503_12_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram816_run0 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram816_right : Option (Grid 11) := box17503_12_gram816_rightRows.map Grid.ofRows
private theorem box17503_12_gram816_right_eq : splitChild? row17503Orientation.signs box17503_12_gram816_run0 0 0 1 8 (115346340908974) true = box17503_12_gram816_right := by decide +kernel

private def box17503_12_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram816_left.bind (run row17503Orientation.signs 8 0x8120821021766194718391a2615272a1872182a064802180729682a5a285605292a14081a25182a0a980218051a850a8518384a1a08190818031))).map Grid.toRows)
private def box17503_12_gram817_run0 : Option (Grid 11) := box17503_12_gram817_run0Rows.map Grid.ofRows
private theorem box17503_12_gram817_run0_eq : (box17503_12_gram816_left.bind (run row17503Orientation.signs 8 0x8120821021766194718391a2615272a1872182a064802180729682a5a285605292a14081a25182a0a980218051a850a8518384a1a08190818031)) = box17503_12_gram817_run0 := by decide +kernel

private def box17503_12_gram817_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram817_run0.bind (run row17503Orientation.signs 8 0x8120821021766194718391a2615272a1872182a064802180729682a5a285605292a14081a25182a0a980))).map Grid.toRows)
private def box17503_12_gram817_run8 : Option (Grid 11) := box17503_12_gram817_run8Rows.map Grid.ofRows
private theorem box17503_12_gram817_run8_eq : (box17503_12_gram817_run0.bind (run row17503Orientation.signs 8 0x8120821021766194718391a2615272a1872182a064802180729682a5a285605292a14081a25182a0a980)) = box17503_12_gram817_run8 := by decide +kernel

private def box17503_12_gram817_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram817_run8.bind (run row17503Orientation.signs 8 0x8120821021766194718391a2615272a1872182a0648021807296))).map Grid.toRows)
private def box17503_12_gram817_run16 : Option (Grid 11) := box17503_12_gram817_run16Rows.map Grid.ofRows
private theorem box17503_12_gram817_run16_eq : (box17503_12_gram817_run8.bind (run row17503Orientation.signs 8 0x8120821021766194718391a2615272a1872182a0648021807296)) = box17503_12_gram817_run16 := by decide +kernel

private def box17503_12_gram817_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram817_run16.bind (run row17503Orientation.signs 5 0x81208210217661947183))).map Grid.toRows)
private def box17503_12_gram817_run24 : Option (Grid 11) := box17503_12_gram817_run24Rows.map Grid.ofRows
private theorem box17503_12_gram817_run24_eq : (box17503_12_gram817_run16.bind (run row17503Orientation.signs 5 0x81208210217661947183)) = box17503_12_gram817_run24 := by decide +kernel

private theorem box17503_12_gram817_run : box17503_12_gram816_left.bind (run row17503Orientation.signs 29 0x8120821021766194718391a2615272a1872182a064802180729682a5a285605292a14081a25182a0a980218051a850a8518384a1a08190818031) = box17503_12_gram817_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8120821021766194718391a2615272a1872182a064802180729682a5a285605292a14081a25182a0a980218051a850a8518384a1a08190818031 box17503_12_gram817_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8120821021766194718391a2615272a1872182a064802180729682a5a285605292a14081a25182a0a980 box17503_12_gram817_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8120821021766194718391a2615272a1872182a0648021807296 box17503_12_gram817_run16_eq (box17503_12_gram817_run24_eq)))

def box17503_12_gram817 : Tree 11 := .close 29 0x8120821021766194718391a2615272a1872182a064802180729682a5a285605292a14081a25182a0a980218051a850a8518384a1a08190818031
private theorem box17503_12_gram817_checked : box17503_12_gram817.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram816_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram817_run (by decide +kernel)

private def box17503_12_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram816_right.bind (run row17503Orientation.signs 8 0xa852a2717261218082406120427682a5a2856194825472514280218064a972965183605297a175a174a192a142a021a0a980512075a853a891a851a850a8718387a184a1a381a081908140818031))).map Grid.toRows)
private def box17503_12_gram818_run0 : Option (Grid 11) := box17503_12_gram818_run0Rows.map Grid.ofRows
private theorem box17503_12_gram818_run0_eq : (box17503_12_gram816_right.bind (run row17503Orientation.signs 8 0xa852a2717261218082406120427682a5a2856194825472514280218064a972965183605297a175a174a192a142a021a0a980512075a853a891a851a850a8718387a184a1a381a081908140818031)) = box17503_12_gram818_run0 := by decide +kernel

private def box17503_12_gram818_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram818_run0.bind (run row17503Orientation.signs 8 0xa852a2717261218082406120427682a5a2856194825472514280218064a972965183605297a175a174a192a142a021a0a980512075a853a891a851a850a8))).map Grid.toRows)
private def box17503_12_gram818_run8 : Option (Grid 11) := box17503_12_gram818_run8Rows.map Grid.ofRows
private theorem box17503_12_gram818_run8_eq : (box17503_12_gram818_run0.bind (run row17503Orientation.signs 8 0xa852a2717261218082406120427682a5a2856194825472514280218064a972965183605297a175a174a192a142a021a0a980512075a853a891a851a850a8)) = box17503_12_gram818_run8 := by decide +kernel

private def box17503_12_gram818_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram818_run8.bind (run row17503Orientation.signs 8 0xa852a2717261218082406120427682a5a2856194825472514280218064a972965183605297a175a174a192a142a0))).map Grid.toRows)
private def box17503_12_gram818_run16 : Option (Grid 11) := box17503_12_gram818_run16Rows.map Grid.ofRows
private theorem box17503_12_gram818_run16_eq : (box17503_12_gram818_run8.bind (run row17503Orientation.signs 8 0xa852a2717261218082406120427682a5a2856194825472514280218064a972965183605297a175a174a192a142a0)) = box17503_12_gram818_run16 := by decide +kernel

private def box17503_12_gram818_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram818_run16.bind (run row17503Orientation.signs 8 0xa852a2717261218082406120427682a5a2856194825472514280218064a9))).map Grid.toRows)
private def box17503_12_gram818_run24 : Option (Grid 11) := box17503_12_gram818_run24Rows.map Grid.ofRows
private theorem box17503_12_gram818_run24_eq : (box17503_12_gram818_run16.bind (run row17503Orientation.signs 8 0xa852a2717261218082406120427682a5a2856194825472514280218064a9)) = box17503_12_gram818_run24 := by decide +kernel

private def box17503_12_gram818_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram818_run24.bind (run row17503Orientation.signs 7 0xa852a27172612180824061204276))).map Grid.toRows)
private def box17503_12_gram818_run32 : Option (Grid 11) := box17503_12_gram818_run32Rows.map Grid.ofRows
private theorem box17503_12_gram818_run32_eq : (box17503_12_gram818_run24.bind (run row17503Orientation.signs 7 0xa852a27172612180824061204276)) = box17503_12_gram818_run32 := by decide +kernel

private theorem box17503_12_gram818_run : box17503_12_gram816_right.bind (run row17503Orientation.signs 39 0xa852a2717261218082406120427682a5a2856194825472514280218064a972965183605297a175a174a192a142a021a0a980512075a853a891a851a850a8718387a184a1a381a081908140818031) = box17503_12_gram818_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0xa852a2717261218082406120427682a5a2856194825472514280218064a972965183605297a175a174a192a142a021a0a980512075a853a891a851a850a8718387a184a1a381a081908140818031 box17503_12_gram818_run0_eq (run_from_eq row17503Orientation.signs 8 23 0xa852a2717261218082406120427682a5a2856194825472514280218064a972965183605297a175a174a192a142a021a0a980512075a853a891a851a850a8 box17503_12_gram818_run8_eq (run_from_eq row17503Orientation.signs 8 15 0xa852a2717261218082406120427682a5a2856194825472514280218064a972965183605297a175a174a192a142a0 box17503_12_gram818_run16_eq (run_from_eq row17503Orientation.signs 8 7 0xa852a2717261218082406120427682a5a2856194825472514280218064a9 box17503_12_gram818_run24_eq (box17503_12_gram818_run32_eq))))

def box17503_12_gram818 : Tree 11 := .close 39 0xa852a2717261218082406120427682a5a2856194825472514280218064a972965183605297a175a174a192a142a021a0a980512075a853a891a851a850a8718387a184a1a381a081908140818031
private theorem box17503_12_gram818_checked : box17503_12_gram818.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram816_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram818_run (by decide +kernel)

def box17503_12_gram816 : Tree 11 := .split 8 0xa38553a8a38553a8748387a184a1a381 1 8 (115346340908974) box17503_12_gram817 box17503_12_gram818
private theorem box17503_12_gram816_checked : box17503_12_gram816.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram815_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram816_run box17503_12_gram816_left_eq box17503_12_gram816_right_eq box17503_12_gram817_checked box17503_12_gram818_checked

private def box17503_12_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram815_right.bind (run row17503Orientation.signs 8 0x74a1745375a154a151a85183438175a853a884a1a381))).map Grid.toRows)
private def box17503_12_gram819_run0 : Option (Grid 11) := box17503_12_gram819_run0Rows.map Grid.ofRows
private theorem box17503_12_gram819_run0_eq : (box17503_12_gram815_right.bind (run row17503Orientation.signs 8 0x74a1745375a154a151a85183438175a853a884a1a381)) = box17503_12_gram819_run0 := by decide +kernel

private def box17503_12_gram819_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram819_run0.bind (run row17503Orientation.signs 3 0x74a1745375a1))).map Grid.toRows)
private def box17503_12_gram819_run8 : Option (Grid 11) := box17503_12_gram819_run8Rows.map Grid.ofRows
private theorem box17503_12_gram819_run8_eq : (box17503_12_gram819_run0.bind (run row17503Orientation.signs 3 0x74a1745375a1)) = box17503_12_gram819_run8 := by decide +kernel

private theorem box17503_12_gram819_run : box17503_12_gram815_right.bind (run row17503Orientation.signs 11 0x74a1745375a154a151a85183438175a853a884a1a381) = box17503_12_gram819_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x74a1745375a154a151a85183438175a853a884a1a381 box17503_12_gram819_run0_eq (box17503_12_gram819_run8_eq)

private def box17503_12_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram819_run8 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram819_left : Option (Grid 11) := box17503_12_gram819_leftRows.map Grid.ofRows
private theorem box17503_12_gram819_left_eq : splitChild? row17503Orientation.signs box17503_12_gram819_run8 0 0 1 8 (115346340908974) false = box17503_12_gram819_left := by decide +kernel

private def box17503_12_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram819_run8 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram819_right : Option (Grid 11) := box17503_12_gram819_rightRows.map Grid.ofRows
private theorem box17503_12_gram819_right_eq : splitChild? row17503Orientation.signs box17503_12_gram819_run8 0 0 1 8 (115346340908974) true = box17503_12_gram819_right := by decide +kernel

private def box17503_12_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram819_left.bind (run row17503Orientation.signs 8 0x862060848692605292a1408184a082a0a980218050a882a5a28582a140a1a081a25180312180))).map Grid.toRows)
private def box17503_12_gram820_run0 : Option (Grid 11) := box17503_12_gram820_run0Rows.map Grid.ofRows
private theorem box17503_12_gram820_run0_eq : (box17503_12_gram819_left.bind (run row17503Orientation.signs 8 0x862060848692605292a1408184a082a0a980218050a882a5a28582a140a1a081a25180312180)) = box17503_12_gram820_run0 := by decide +kernel

private def box17503_12_gram820_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram820_run0.bind (run row17503Orientation.signs 8 0x862060848692605292a1408184a082a0a980218050a8))).map Grid.toRows)
private def box17503_12_gram820_run8 : Option (Grid 11) := box17503_12_gram820_run8Rows.map Grid.ofRows
private theorem box17503_12_gram820_run8_eq : (box17503_12_gram820_run0.bind (run row17503Orientation.signs 8 0x862060848692605292a1408184a082a0a980218050a8)) = box17503_12_gram820_run8 := by decide +kernel

private def box17503_12_gram820_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram820_run8.bind (run row17503Orientation.signs 3 0x862060848692))).map Grid.toRows)
private def box17503_12_gram820_run16 : Option (Grid 11) := box17503_12_gram820_run16Rows.map Grid.ofRows
private theorem box17503_12_gram820_run16_eq : (box17503_12_gram820_run8.bind (run row17503Orientation.signs 3 0x862060848692)) = box17503_12_gram820_run16 := by decide +kernel

private theorem box17503_12_gram820_run : box17503_12_gram819_left.bind (run row17503Orientation.signs 19 0x862060848692605292a1408184a082a0a980218050a882a5a28582a140a1a081a25180312180) = box17503_12_gram820_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x862060848692605292a1408184a082a0a980218050a882a5a28582a140a1a081a25180312180 box17503_12_gram820_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x862060848692605292a1408184a082a0a980218050a8 box17503_12_gram820_run8_eq (box17503_12_gram820_run16_eq))

def box17503_12_gram820 : Tree 11 := .close 19 0x862060848692605292a1408184a082a0a980218050a882a5a28582a140a1a081a25180312180
private theorem box17503_12_gram820_checked : box17503_12_gram820.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram819_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram820_run (by decide +kernel)

private def box17503_12_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram819_right.bind (run row17503Orientation.signs 8 0xa14221808240427682a5a28572a142a182a064807296a285605292a14081a251425182a0a9802180215091a851a850a8a08190818031))).map Grid.toRows)
private def box17503_12_gram821_run0 : Option (Grid 11) := box17503_12_gram821_run0Rows.map Grid.ofRows
private theorem box17503_12_gram821_run0_eq : (box17503_12_gram819_right.bind (run row17503Orientation.signs 8 0xa14221808240427682a5a28572a142a182a064807296a285605292a14081a251425182a0a9802180215091a851a850a8a08190818031)) = box17503_12_gram821_run0 := by decide +kernel

private def box17503_12_gram821_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram821_run0.bind (run row17503Orientation.signs 8 0xa14221808240427682a5a28572a142a182a064807296a285605292a14081a251425182a0a980))).map Grid.toRows)
private def box17503_12_gram821_run8 : Option (Grid 11) := box17503_12_gram821_run8Rows.map Grid.ofRows
private theorem box17503_12_gram821_run8_eq : (box17503_12_gram821_run0.bind (run row17503Orientation.signs 8 0xa14221808240427682a5a28572a142a182a064807296a285605292a14081a251425182a0a980)) = box17503_12_gram821_run8 := by decide +kernel

private def box17503_12_gram821_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram821_run8.bind (run row17503Orientation.signs 8 0xa14221808240427682a5a28572a142a182a064807296))).map Grid.toRows)
private def box17503_12_gram821_run16 : Option (Grid 11) := box17503_12_gram821_run16Rows.map Grid.ofRows
private theorem box17503_12_gram821_run16_eq : (box17503_12_gram821_run8.bind (run row17503Orientation.signs 8 0xa14221808240427682a5a28572a142a182a064807296)) = box17503_12_gram821_run16 := by decide +kernel

private def box17503_12_gram821_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram821_run16.bind (run row17503Orientation.signs 3 0xa14221808240))).map Grid.toRows)
private def box17503_12_gram821_run24 : Option (Grid 11) := box17503_12_gram821_run24Rows.map Grid.ofRows
private theorem box17503_12_gram821_run24_eq : (box17503_12_gram821_run16.bind (run row17503Orientation.signs 3 0xa14221808240)) = box17503_12_gram821_run24 := by decide +kernel

private theorem box17503_12_gram821_run : box17503_12_gram819_right.bind (run row17503Orientation.signs 27 0xa14221808240427682a5a28572a142a182a064807296a285605292a14081a251425182a0a9802180215091a851a850a8a08190818031) = box17503_12_gram821_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa14221808240427682a5a28572a142a182a064807296a285605292a14081a251425182a0a9802180215091a851a850a8a08190818031 box17503_12_gram821_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa14221808240427682a5a28572a142a182a064807296a285605292a14081a251425182a0a980 box17503_12_gram821_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa14221808240427682a5a28572a142a182a064807296 box17503_12_gram821_run16_eq (box17503_12_gram821_run24_eq)))

def box17503_12_gram821 : Tree 11 := .close 27 0xa14221808240427682a5a28572a142a182a064807296a285605292a14081a251425182a0a9802180215091a851a850a8a08190818031
private theorem box17503_12_gram821_checked : box17503_12_gram821.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram819_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram821_run (by decide +kernel)

def box17503_12_gram819 : Tree 11 := .split 11 0x74a1745375a154a151a85183438175a853a884a1a381 1 8 (115346340908974) box17503_12_gram820 box17503_12_gram821
private theorem box17503_12_gram819_checked : box17503_12_gram819.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram815_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram819_run box17503_12_gram819_left_eq box17503_12_gram819_right_eq box17503_12_gram820_checked box17503_12_gram821_checked

def box17503_12_gram815 : Tree 11 := .split 5 0xa385438190a1a981a041 8 10 (-162524551325044) box17503_12_gram816 box17503_12_gram819
private theorem box17503_12_gram815_checked : box17503_12_gram815.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram814_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram815_run box17503_12_gram815_left_eq box17503_12_gram815_right_eq box17503_12_gram816_checked box17503_12_gram819_checked

private def box17503_12_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram814_right.bind (run row17503Orientation.signs 7 0x64a9a980908191a490a1a981a081))).map Grid.toRows)
private def box17503_12_gram822_run0 : Option (Grid 11) := box17503_12_gram822_run0Rows.map Grid.ofRows
private theorem box17503_12_gram822_run0_eq : (box17503_12_gram814_right.bind (run row17503Orientation.signs 7 0x64a9a980908191a490a1a981a081)) = box17503_12_gram822_run0 := by decide +kernel

private theorem box17503_12_gram822_run : box17503_12_gram814_right.bind (run row17503Orientation.signs 7 0x64a9a980908191a490a1a981a081) = box17503_12_gram822_run0 :=
  box17503_12_gram822_run0_eq

private def box17503_12_gram822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram822_run0 0 0 8 10 (-162524551325044) false).map Grid.toRows)
private def box17503_12_gram822_left : Option (Grid 11) := box17503_12_gram822_leftRows.map Grid.ofRows
private theorem box17503_12_gram822_left_eq : splitChild? row17503Orientation.signs box17503_12_gram822_run0 0 0 8 10 (-162524551325044) false = box17503_12_gram822_left := by decide +kernel

private def box17503_12_gram822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram822_run0 0 0 8 10 (-162524551325044) true).map Grid.toRows)
private def box17503_12_gram822_right : Option (Grid 11) := box17503_12_gram822_rightRows.map Grid.ofRows
private theorem box17503_12_gram822_right_eq : splitChild? row17503Orientation.signs box17503_12_gram822_run0 0 0 8 10 (-162524551325044) true = box17503_12_gram822_right := by decide +kernel

private def box17503_12_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram822_left.bind (run row17503Orientation.signs 8 0x64a953a86194a371a98064a995a891a8718387a184a1a081a980))).map Grid.toRows)
private def box17503_12_gram823_run0 : Option (Grid 11) := box17503_12_gram823_run0Rows.map Grid.ofRows
private theorem box17503_12_gram823_run0_eq : (box17503_12_gram822_left.bind (run row17503Orientation.signs 8 0x64a953a86194a371a98064a995a891a8718387a184a1a081a980)) = box17503_12_gram823_run0 := by decide +kernel

private def box17503_12_gram823_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram823_run0.bind (run row17503Orientation.signs 5 0x64a953a86194a371a980))).map Grid.toRows)
private def box17503_12_gram823_run8 : Option (Grid 11) := box17503_12_gram823_run8Rows.map Grid.ofRows
private theorem box17503_12_gram823_run8_eq : (box17503_12_gram823_run0.bind (run row17503Orientation.signs 5 0x64a953a86194a371a980)) = box17503_12_gram823_run8 := by decide +kernel

private theorem box17503_12_gram823_run : box17503_12_gram822_left.bind (run row17503Orientation.signs 13 0x64a953a86194a371a98064a995a891a8718387a184a1a081a980) = box17503_12_gram823_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x64a953a86194a371a98064a995a891a8718387a184a1a081a980 box17503_12_gram823_run0_eq (box17503_12_gram823_run8_eq)

private def box17503_12_gram823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram823_run8 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram823_left : Option (Grid 11) := box17503_12_gram823_leftRows.map Grid.ofRows
private theorem box17503_12_gram823_left_eq : splitChild? row17503Orientation.signs box17503_12_gram823_run8 0 0 1 8 (115346340908974) false = box17503_12_gram823_left := by decide +kernel

private def box17503_12_gram823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram823_run8 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram823_right : Option (Grid 11) := box17503_12_gram823_rightRows.map Grid.ofRows
private theorem box17503_12_gram823_right_eq : splitChild? row17503Orientation.signs box17503_12_gram823_run8 0 0 1 8 (115346340908974) true = box17503_12_gram823_right := by decide +kernel

private def box17503_12_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram823_left.bind (run row17503Orientation.signs 8 0x82a5a285a271726121808240612042107296429684a192a1408180312180))).map Grid.toRows)
private def box17503_12_gram824_run0 : Option (Grid 11) := box17503_12_gram824_run0Rows.map Grid.ofRows
private theorem box17503_12_gram824_run0_eq : (box17503_12_gram823_left.bind (run row17503Orientation.signs 8 0x82a5a285a271726121808240612042107296429684a192a1408180312180)) = box17503_12_gram824_run0 := by decide +kernel

private def box17503_12_gram824_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram824_run0.bind (run row17503Orientation.signs 7 0x82a5a285a2717261218082406120))).map Grid.toRows)
private def box17503_12_gram824_run8 : Option (Grid 11) := box17503_12_gram824_run8Rows.map Grid.ofRows
private theorem box17503_12_gram824_run8_eq : (box17503_12_gram824_run0.bind (run row17503Orientation.signs 7 0x82a5a285a2717261218082406120)) = box17503_12_gram824_run8 := by decide +kernel

private theorem box17503_12_gram824_run : box17503_12_gram823_left.bind (run row17503Orientation.signs 15 0x82a5a285a271726121808240612042107296429684a192a1408180312180) = box17503_12_gram824_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x82a5a285a271726121808240612042107296429684a192a1408180312180 box17503_12_gram824_run0_eq (box17503_12_gram824_run8_eq)

def box17503_12_gram824 : Tree 11 := .close 15 0x82a5a285a271726121808240612042107296429684a192a1408180312180
private theorem box17503_12_gram824_checked : box17503_12_gram824.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram823_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram824_run (by decide +kernel)

private def box17503_12_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram823_right.bind (run row17503Orientation.signs 8 0x715275a172612180824061a95198429692766194954397a154a192a142a193817251a94142a021a075a853a891a851a8a3985198a09895a3718387a1a38193814381a081908140818031))).map Grid.toRows)
private def box17503_12_gram825_run0 : Option (Grid 11) := box17503_12_gram825_run0Rows.map Grid.ofRows
private theorem box17503_12_gram825_run0_eq : (box17503_12_gram823_right.bind (run row17503Orientation.signs 8 0x715275a172612180824061a95198429692766194954397a154a192a142a193817251a94142a021a075a853a891a851a8a3985198a09895a3718387a1a38193814381a081908140818031)) = box17503_12_gram825_run0 := by decide +kernel

private def box17503_12_gram825_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram825_run0.bind (run row17503Orientation.signs 8 0x715275a172612180824061a95198429692766194954397a154a192a142a193817251a94142a021a075a853a891a851a8a3985198a09895a37183))).map Grid.toRows)
private def box17503_12_gram825_run8 : Option (Grid 11) := box17503_12_gram825_run8Rows.map Grid.ofRows
private theorem box17503_12_gram825_run8_eq : (box17503_12_gram825_run0.bind (run row17503Orientation.signs 8 0x715275a172612180824061a95198429692766194954397a154a192a142a193817251a94142a021a075a853a891a851a8a3985198a09895a37183)) = box17503_12_gram825_run8 := by decide +kernel

private def box17503_12_gram825_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram825_run8.bind (run row17503Orientation.signs 8 0x715275a172612180824061a95198429692766194954397a154a192a142a193817251a94142a021a075a8))).map Grid.toRows)
private def box17503_12_gram825_run16 : Option (Grid 11) := box17503_12_gram825_run16Rows.map Grid.ofRows
private theorem box17503_12_gram825_run16_eq : (box17503_12_gram825_run8.bind (run row17503Orientation.signs 8 0x715275a172612180824061a95198429692766194954397a154a192a142a193817251a94142a021a075a8)) = box17503_12_gram825_run16 := by decide +kernel

private def box17503_12_gram825_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram825_run16.bind (run row17503Orientation.signs 8 0x715275a172612180824061a95198429692766194954397a154a1))).map Grid.toRows)
private def box17503_12_gram825_run24 : Option (Grid 11) := box17503_12_gram825_run24Rows.map Grid.ofRows
private theorem box17503_12_gram825_run24_eq : (box17503_12_gram825_run16.bind (run row17503Orientation.signs 8 0x715275a172612180824061a95198429692766194954397a154a1)) = box17503_12_gram825_run24 := by decide +kernel

private def box17503_12_gram825_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram825_run24.bind (run row17503Orientation.signs 5 0x715275a1726121808240))).map Grid.toRows)
private def box17503_12_gram825_run32 : Option (Grid 11) := box17503_12_gram825_run32Rows.map Grid.ofRows
private theorem box17503_12_gram825_run32_eq : (box17503_12_gram825_run24.bind (run row17503Orientation.signs 5 0x715275a1726121808240)) = box17503_12_gram825_run32 := by decide +kernel

private theorem box17503_12_gram825_run : box17503_12_gram823_right.bind (run row17503Orientation.signs 37 0x715275a172612180824061a95198429692766194954397a154a192a142a193817251a94142a021a075a853a891a851a8a3985198a09895a3718387a1a38193814381a081908140818031) = box17503_12_gram825_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x715275a172612180824061a95198429692766194954397a154a192a142a193817251a94142a021a075a853a891a851a8a3985198a09895a3718387a1a38193814381a081908140818031 box17503_12_gram825_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x715275a172612180824061a95198429692766194954397a154a192a142a193817251a94142a021a075a853a891a851a8a3985198a09895a37183 box17503_12_gram825_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x715275a172612180824061a95198429692766194954397a154a192a142a193817251a94142a021a075a8 box17503_12_gram825_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x715275a172612180824061a95198429692766194954397a154a1 box17503_12_gram825_run24_eq (box17503_12_gram825_run32_eq))))

def box17503_12_gram825 : Tree 11 := .close 37 0x715275a172612180824061a95198429692766194954397a154a192a142a193817251a94142a021a075a853a891a851a8a3985198a09895a3718387a1a38193814381a081908140818031
private theorem box17503_12_gram825_checked : box17503_12_gram825.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram823_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram825_run (by decide +kernel)

def box17503_12_gram823 : Tree 11 := .split 13 0x64a953a86194a371a98064a995a891a8718387a184a1a081a980 1 8 (115346340908974) box17503_12_gram824 box17503_12_gram825
private theorem box17503_12_gram823_checked : box17503_12_gram823.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram822_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram823_run box17503_12_gram823_left_eq box17503_12_gram823_right_eq box17503_12_gram824_checked box17503_12_gram825_checked

private def box17503_12_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram822_right.bind (run row17503Orientation.signs 5 0xa38595a853a891a8a381))).map Grid.toRows)
private def box17503_12_gram826_run0 : Option (Grid 11) := box17503_12_gram826_run0Rows.map Grid.ofRows
private theorem box17503_12_gram826_run0_eq : (box17503_12_gram822_right.bind (run row17503Orientation.signs 5 0xa38595a853a891a8a381)) = box17503_12_gram826_run0 := by decide +kernel

private theorem box17503_12_gram826_run : box17503_12_gram822_right.bind (run row17503Orientation.signs 5 0xa38595a853a891a8a381) = box17503_12_gram826_run0 :=
  box17503_12_gram826_run0_eq

private def box17503_12_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram826_run0 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram826_left : Option (Grid 11) := box17503_12_gram826_leftRows.map Grid.ofRows
private theorem box17503_12_gram826_left_eq : splitChild? row17503Orientation.signs box17503_12_gram826_run0 0 0 1 8 (115346340908974) false = box17503_12_gram826_left := by decide +kernel

private def box17503_12_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram826_run0 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram826_right : Option (Grid 11) := box17503_12_gram826_rightRows.map Grid.ofRows
private theorem box17503_12_gram826_right_eq : splitChild? row17503Orientation.signs box17503_12_gram826_run0 0 0 1 8 (115346340908974) true = box17503_12_gram826_right := by decide +kernel

private def box17503_12_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram826_left.bind (run row17503Orientation.signs 8 0x2176619491a2615272a16480218082a5a2858692605292a1a25182a0a980218051a850a8518384a1a081908140818031))).map Grid.toRows)
private def box17503_12_gram827_run0 : Option (Grid 11) := box17503_12_gram827_run0Rows.map Grid.ofRows
private theorem box17503_12_gram827_run0_eq : (box17503_12_gram826_left.bind (run row17503Orientation.signs 8 0x2176619491a2615272a16480218082a5a2858692605292a1a25182a0a980218051a850a8518384a1a081908140818031)) = box17503_12_gram827_run0 := by decide +kernel

private def box17503_12_gram827_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram827_run0.bind (run row17503Orientation.signs 8 0x2176619491a2615272a16480218082a5a2858692605292a1a25182a0a9802180))).map Grid.toRows)
private def box17503_12_gram827_run8 : Option (Grid 11) := box17503_12_gram827_run8Rows.map Grid.ofRows
private theorem box17503_12_gram827_run8_eq : (box17503_12_gram827_run0.bind (run row17503Orientation.signs 8 0x2176619491a2615272a16480218082a5a2858692605292a1a25182a0a9802180)) = box17503_12_gram827_run8 := by decide +kernel

private def box17503_12_gram827_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram827_run8.bind (run row17503Orientation.signs 8 0x2176619491a2615272a16480218082a5))).map Grid.toRows)
private def box17503_12_gram827_run16 : Option (Grid 11) := box17503_12_gram827_run16Rows.map Grid.ofRows
private theorem box17503_12_gram827_run16_eq : (box17503_12_gram827_run8.bind (run row17503Orientation.signs 8 0x2176619491a2615272a16480218082a5)) = box17503_12_gram827_run16 := by decide +kernel

private theorem box17503_12_gram827_run : box17503_12_gram826_left.bind (run row17503Orientation.signs 24 0x2176619491a2615272a16480218082a5a2858692605292a1a25182a0a980218051a850a8518384a1a081908140818031) = box17503_12_gram827_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x2176619491a2615272a16480218082a5a2858692605292a1a25182a0a980218051a850a8518384a1a081908140818031 box17503_12_gram827_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x2176619491a2615272a16480218082a5a2858692605292a1a25182a0a9802180 box17503_12_gram827_run8_eq (box17503_12_gram827_run16_eq))

def box17503_12_gram827 : Tree 11 := .close 24 0x2176619491a2615272a16480218082a5a2858692605292a1a25182a0a980218051a850a8518384a1a081908140818031
private theorem box17503_12_gram827_checked : box17503_12_gram827.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram826_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram827_run (by decide +kernel)

private def box17503_12_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram826_right.bind (run row17503Orientation.signs 8 0x21a5517275a1a2717261752121808240612051a8519842966194954354a192a172a1438182a0648042802180519882a5a28595a3605293814081867182a042a021a08490a98053a891a851a850a861949184718387a184a1a381a081908140818031))).map Grid.toRows)
private def box17503_12_gram828_run0 : Option (Grid 11) := box17503_12_gram828_run0Rows.map Grid.ofRows
private theorem box17503_12_gram828_run0_eq : (box17503_12_gram826_right.bind (run row17503Orientation.signs 8 0x21a5517275a1a2717261752121808240612051a8519842966194954354a192a172a1438182a0648042802180519882a5a28595a3605293814081867182a042a021a08490a98053a891a851a850a861949184718387a184a1a381a081908140818031)) = box17503_12_gram828_run0 := by decide +kernel

private def box17503_12_gram828_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram828_run0.bind (run row17503Orientation.signs 8 0x21a5517275a1a2717261752121808240612051a8519842966194954354a192a172a1438182a0648042802180519882a5a28595a3605293814081867182a042a021a08490a98053a891a851a850a861949184))).map Grid.toRows)
private def box17503_12_gram828_run8 : Option (Grid 11) := box17503_12_gram828_run8Rows.map Grid.ofRows
private theorem box17503_12_gram828_run8_eq : (box17503_12_gram828_run0.bind (run row17503Orientation.signs 8 0x21a5517275a1a2717261752121808240612051a8519842966194954354a192a172a1438182a0648042802180519882a5a28595a3605293814081867182a042a021a08490a98053a891a851a850a861949184)) = box17503_12_gram828_run8 := by decide +kernel

private def box17503_12_gram828_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram828_run8.bind (run row17503Orientation.signs 8 0x21a5517275a1a2717261752121808240612051a8519842966194954354a192a172a1438182a0648042802180519882a5a28595a3605293814081867182a042a021a0))).map Grid.toRows)
private def box17503_12_gram828_run16 : Option (Grid 11) := box17503_12_gram828_run16Rows.map Grid.ofRows
private theorem box17503_12_gram828_run16_eq : (box17503_12_gram828_run8.bind (run row17503Orientation.signs 8 0x21a5517275a1a2717261752121808240612051a8519842966194954354a192a172a1438182a0648042802180519882a5a28595a3605293814081867182a042a021a0)) = box17503_12_gram828_run16 := by decide +kernel

private def box17503_12_gram828_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram828_run16.bind (run row17503Orientation.signs 8 0x21a5517275a1a2717261752121808240612051a8519842966194954354a192a172a1438182a0648042802180519882a5a285))).map Grid.toRows)
private def box17503_12_gram828_run24 : Option (Grid 11) := box17503_12_gram828_run24Rows.map Grid.ofRows
private theorem box17503_12_gram828_run24_eq : (box17503_12_gram828_run16.bind (run row17503Orientation.signs 8 0x21a5517275a1a2717261752121808240612051a8519842966194954354a192a172a1438182a0648042802180519882a5a285)) = box17503_12_gram828_run24 := by decide +kernel

private def box17503_12_gram828_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram828_run24.bind (run row17503Orientation.signs 8 0x21a5517275a1a2717261752121808240612051a8519842966194954354a192a172a1))).map Grid.toRows)
private def box17503_12_gram828_run32 : Option (Grid 11) := box17503_12_gram828_run32Rows.map Grid.ofRows
private theorem box17503_12_gram828_run32_eq : (box17503_12_gram828_run24.bind (run row17503Orientation.signs 8 0x21a5517275a1a2717261752121808240612051a8519842966194954354a192a172a1)) = box17503_12_gram828_run32 := by decide +kernel

private def box17503_12_gram828_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram828_run32.bind (run row17503Orientation.signs 8 0x21a5517275a1a27172617521218082406120))).map Grid.toRows)
private def box17503_12_gram828_run40 : Option (Grid 11) := box17503_12_gram828_run40Rows.map Grid.ofRows
private theorem box17503_12_gram828_run40_eq : (box17503_12_gram828_run32.bind (run row17503Orientation.signs 8 0x21a5517275a1a27172617521218082406120)) = box17503_12_gram828_run40 := by decide +kernel

private def box17503_12_gram828_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram828_run40.bind (run row17503Orientation.signs 1 0x21a5))).map Grid.toRows)
private def box17503_12_gram828_run48 : Option (Grid 11) := box17503_12_gram828_run48Rows.map Grid.ofRows
private theorem box17503_12_gram828_run48_eq : (box17503_12_gram828_run40.bind (run row17503Orientation.signs 1 0x21a5)) = box17503_12_gram828_run48 := by decide +kernel

private theorem box17503_12_gram828_run : box17503_12_gram826_right.bind (run row17503Orientation.signs 49 0x21a5517275a1a2717261752121808240612051a8519842966194954354a192a172a1438182a0648042802180519882a5a28595a3605293814081867182a042a021a08490a98053a891a851a850a861949184718387a184a1a381a081908140818031) = box17503_12_gram828_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x21a5517275a1a2717261752121808240612051a8519842966194954354a192a172a1438182a0648042802180519882a5a28595a3605293814081867182a042a021a08490a98053a891a851a850a861949184718387a184a1a381a081908140818031 box17503_12_gram828_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x21a5517275a1a2717261752121808240612051a8519842966194954354a192a172a1438182a0648042802180519882a5a28595a3605293814081867182a042a021a08490a98053a891a851a850a861949184 box17503_12_gram828_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x21a5517275a1a2717261752121808240612051a8519842966194954354a192a172a1438182a0648042802180519882a5a28595a3605293814081867182a042a021a0 box17503_12_gram828_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x21a5517275a1a2717261752121808240612051a8519842966194954354a192a172a1438182a0648042802180519882a5a285 box17503_12_gram828_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x21a5517275a1a2717261752121808240612051a8519842966194954354a192a172a1 box17503_12_gram828_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x21a5517275a1a27172617521218082406120 box17503_12_gram828_run40_eq (box17503_12_gram828_run48_eq))))))

def box17503_12_gram828 : Tree 11 := .close 49 0x21a5517275a1a2717261752121808240612051a8519842966194954354a192a172a1438182a0648042802180519882a5a28595a3605293814081867182a042a021a08490a98053a891a851a850a861949184718387a184a1a381a081908140818031
private theorem box17503_12_gram828_checked : box17503_12_gram828.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram826_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram828_run (by decide +kernel)

def box17503_12_gram826 : Tree 11 := .split 5 0xa38595a853a891a8a381 1 8 (115346340908974) box17503_12_gram827 box17503_12_gram828
private theorem box17503_12_gram826_checked : box17503_12_gram826.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram822_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram826_run box17503_12_gram826_left_eq box17503_12_gram826_right_eq box17503_12_gram827_checked box17503_12_gram828_checked

def box17503_12_gram822 : Tree 11 := .split 7 0x64a9a980908191a490a1a981a081 8 10 (-162524551325044) box17503_12_gram823 box17503_12_gram826
private theorem box17503_12_gram822_checked : box17503_12_gram822.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram814_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram822_run box17503_12_gram822_left_eq box17503_12_gram822_right_eq box17503_12_gram823_checked box17503_12_gram826_checked

def box17503_12_gram814 : Tree 11 := .split 5 0xa0419041a08140818031 1 10 (112815980040712) box17503_12_gram815 box17503_12_gram822
private theorem box17503_12_gram814_checked : box17503_12_gram814.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram813_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram814_run box17503_12_gram814_left_eq box17503_12_gram814_right_eq box17503_12_gram815_checked box17503_12_gram822_checked

private def box17503_12_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram813_right.bind (run row17503Orientation.signs 8 0x908190a1a941903191a8718387a1a0818031))).map Grid.toRows)
private def box17503_12_gram829_run0 : Option (Grid 11) := box17503_12_gram829_run0Rows.map Grid.ofRows
private theorem box17503_12_gram829_run0_eq : (box17503_12_gram813_right.bind (run row17503Orientation.signs 8 0x908190a1a941903191a8718387a1a0818031)) = box17503_12_gram829_run0 := by decide +kernel

private def box17503_12_gram829_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram829_run0.bind (run row17503Orientation.signs 1 0x9081))).map Grid.toRows)
private def box17503_12_gram829_run8 : Option (Grid 11) := box17503_12_gram829_run8Rows.map Grid.ofRows
private theorem box17503_12_gram829_run8_eq : (box17503_12_gram829_run0.bind (run row17503Orientation.signs 1 0x9081)) = box17503_12_gram829_run8 := by decide +kernel

private theorem box17503_12_gram829_run : box17503_12_gram813_right.bind (run row17503Orientation.signs 9 0x908190a1a941903191a8718387a1a0818031) = box17503_12_gram829_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x908190a1a941903191a8718387a1a0818031 box17503_12_gram829_run0_eq (box17503_12_gram829_run8_eq)

private def box17503_12_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram829_run8 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram829_left : Option (Grid 11) := box17503_12_gram829_leftRows.map Grid.ofRows
private theorem box17503_12_gram829_left_eq : splitChild? row17503Orientation.signs box17503_12_gram829_run8 0 0 1 10 (112815980040712) false = box17503_12_gram829_left := by decide +kernel

private def box17503_12_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram829_run8 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram829_right : Option (Grid 11) := box17503_12_gram829_rightRows.map Grid.ofRows
private theorem box17503_12_gram829_right_eq : splitChild? row17503Orientation.signs box17503_12_gram829_run8 0 0 1 10 (112815980040712) true = box17503_12_gram829_right := by decide +kernel

private def box17503_12_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram829_left.bind (run row17503Orientation.signs 2 0x97a1a371))).map Grid.toRows)
private def box17503_12_gram830_run0 : Option (Grid 11) := box17503_12_gram830_run0Rows.map Grid.ofRows
private theorem box17503_12_gram830_run0_eq : (box17503_12_gram829_left.bind (run row17503Orientation.signs 2 0x97a1a371)) = box17503_12_gram830_run0 := by decide +kernel

private theorem box17503_12_gram830_run : box17503_12_gram829_left.bind (run row17503Orientation.signs 2 0x97a1a371) = box17503_12_gram830_run0 :=
  box17503_12_gram830_run0_eq

private def box17503_12_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram830_run0 0 0 8 10 (-162524551325044) false).map Grid.toRows)
private def box17503_12_gram830_left : Option (Grid 11) := box17503_12_gram830_leftRows.map Grid.ofRows
private theorem box17503_12_gram830_left_eq : splitChild? row17503Orientation.signs box17503_12_gram830_run0 0 0 8 10 (-162524551325044) false = box17503_12_gram830_left := by decide +kernel

private def box17503_12_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram830_run0 0 0 8 10 (-162524551325044) true).map Grid.toRows)
private def box17503_12_gram830_right : Option (Grid 11) := box17503_12_gram830_rightRows.map Grid.ofRows
private theorem box17503_12_gram830_right_eq : splitChild? row17503Orientation.signs box17503_12_gram830_run0 0 0 8 10 (-162524551325044) true = box17503_12_gram830_right := by decide +kernel

private def box17503_12_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram830_left.bind (run row17503Orientation.signs 8 0xa09880a5a0855043506240a1608165718690612061a960a953a8a0969076a3856084605275a154a1a6718671657161a953a85198a38595a3504375a154a1a671403161a993a853a85198a098a697a385619495a397a193814381a371a941703164a995a853a891a851a8718387a184a140a1a081a980))).map Grid.toRows)
private def box17503_12_gram831_run0 : Option (Grid 11) := box17503_12_gram831_run0Rows.map Grid.ofRows
private theorem box17503_12_gram831_run0_eq : (box17503_12_gram830_left.bind (run row17503Orientation.signs 8 0xa09880a5a0855043506240a1608165718690612061a960a953a8a0969076a3856084605275a154a1a6718671657161a953a85198a38595a3504375a154a1a671403161a993a853a85198a098a697a385619495a397a193814381a371a941703164a995a853a891a851a8718387a184a140a1a081a980)) = box17503_12_gram831_run0 := by decide +kernel

private def box17503_12_gram831_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram831_run0.bind (run row17503Orientation.signs 8 0xa09880a5a0855043506240a1608165718690612061a960a953a8a0969076a3856084605275a154a1a6718671657161a953a85198a38595a3504375a154a1a671403161a993a853a85198a098a697a385619495a397a193814381a371a941703164a995a853a8))).map Grid.toRows)
private def box17503_12_gram831_run8 : Option (Grid 11) := box17503_12_gram831_run8Rows.map Grid.ofRows
private theorem box17503_12_gram831_run8_eq : (box17503_12_gram831_run0.bind (run row17503Orientation.signs 8 0xa09880a5a0855043506240a1608165718690612061a960a953a8a0969076a3856084605275a154a1a6718671657161a953a85198a38595a3504375a154a1a671403161a993a853a85198a098a697a385619495a397a193814381a371a941703164a995a853a8)) = box17503_12_gram831_run8 := by decide +kernel

private def box17503_12_gram831_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram831_run8.bind (run row17503Orientation.signs 8 0xa09880a5a0855043506240a1608165718690612061a960a953a8a0969076a3856084605275a154a1a6718671657161a953a85198a38595a3504375a154a1a671403161a993a853a85198a098a697a385619495a397a1))).map Grid.toRows)
private def box17503_12_gram831_run16 : Option (Grid 11) := box17503_12_gram831_run16Rows.map Grid.ofRows
private theorem box17503_12_gram831_run16_eq : (box17503_12_gram831_run8.bind (run row17503Orientation.signs 8 0xa09880a5a0855043506240a1608165718690612061a960a953a8a0969076a3856084605275a154a1a6718671657161a953a85198a38595a3504375a154a1a671403161a993a853a85198a098a697a385619495a397a1)) = box17503_12_gram831_run16 := by decide +kernel

private def box17503_12_gram831_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram831_run16.bind (run row17503Orientation.signs 8 0xa09880a5a0855043506240a1608165718690612061a960a953a8a0969076a3856084605275a154a1a6718671657161a953a85198a38595a3504375a154a1a671403161a993a8))).map Grid.toRows)
private def box17503_12_gram831_run24 : Option (Grid 11) := box17503_12_gram831_run24Rows.map Grid.ofRows
private theorem box17503_12_gram831_run24_eq : (box17503_12_gram831_run16.bind (run row17503Orientation.signs 8 0xa09880a5a0855043506240a1608165718690612061a960a953a8a0969076a3856084605275a154a1a6718671657161a953a85198a38595a3504375a154a1a671403161a993a8)) = box17503_12_gram831_run24 := by decide +kernel

private def box17503_12_gram831_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram831_run24.bind (run row17503Orientation.signs 8 0xa09880a5a0855043506240a1608165718690612061a960a953a8a0969076a3856084605275a154a1a6718671657161a953a85198a385))).map Grid.toRows)
private def box17503_12_gram831_run32 : Option (Grid 11) := box17503_12_gram831_run32Rows.map Grid.ofRows
private theorem box17503_12_gram831_run32_eq : (box17503_12_gram831_run24.bind (run row17503Orientation.signs 8 0xa09880a5a0855043506240a1608165718690612061a960a953a8a0969076a3856084605275a154a1a6718671657161a953a85198a385)) = box17503_12_gram831_run32 := by decide +kernel

private def box17503_12_gram831_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram831_run32.bind (run row17503Orientation.signs 8 0xa09880a5a0855043506240a1608165718690612061a960a953a8a0969076a3856084605275a1))).map Grid.toRows)
private def box17503_12_gram831_run40 : Option (Grid 11) := box17503_12_gram831_run40Rows.map Grid.ofRows
private theorem box17503_12_gram831_run40_eq : (box17503_12_gram831_run32.bind (run row17503Orientation.signs 8 0xa09880a5a0855043506240a1608165718690612061a960a953a8a0969076a3856084605275a1)) = box17503_12_gram831_run40 := by decide +kernel

private def box17503_12_gram831_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram831_run40.bind (run row17503Orientation.signs 8 0xa09880a5a0855043506240a1608165718690612061a9))).map Grid.toRows)
private def box17503_12_gram831_run48 : Option (Grid 11) := box17503_12_gram831_run48Rows.map Grid.ofRows
private theorem box17503_12_gram831_run48_eq : (box17503_12_gram831_run40.bind (run row17503Orientation.signs 8 0xa09880a5a0855043506240a1608165718690612061a9)) = box17503_12_gram831_run48 := by decide +kernel

private def box17503_12_gram831_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram831_run48.bind (run row17503Orientation.signs 3 0xa09880a5a085))).map Grid.toRows)
private def box17503_12_gram831_run56 : Option (Grid 11) := box17503_12_gram831_run56Rows.map Grid.ofRows
private theorem box17503_12_gram831_run56_eq : (box17503_12_gram831_run48.bind (run row17503Orientation.signs 3 0xa09880a5a085)) = box17503_12_gram831_run56 := by decide +kernel

private theorem box17503_12_gram831_run : box17503_12_gram830_left.bind (run row17503Orientation.signs 59 0xa09880a5a0855043506240a1608165718690612061a960a953a8a0969076a3856084605275a154a1a6718671657161a953a85198a38595a3504375a154a1a671403161a993a853a85198a098a697a385619495a397a193814381a371a941703164a995a853a891a851a8718387a184a140a1a081a980) = box17503_12_gram831_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0xa09880a5a0855043506240a1608165718690612061a960a953a8a0969076a3856084605275a154a1a6718671657161a953a85198a38595a3504375a154a1a671403161a993a853a85198a098a697a385619495a397a193814381a371a941703164a995a853a891a851a8718387a184a140a1a081a980 box17503_12_gram831_run0_eq (run_from_eq row17503Orientation.signs 8 43 0xa09880a5a0855043506240a1608165718690612061a960a953a8a0969076a3856084605275a154a1a6718671657161a953a85198a38595a3504375a154a1a671403161a993a853a85198a098a697a385619495a397a193814381a371a941703164a995a853a8 box17503_12_gram831_run8_eq (run_from_eq row17503Orientation.signs 8 35 0xa09880a5a0855043506240a1608165718690612061a960a953a8a0969076a3856084605275a154a1a6718671657161a953a85198a38595a3504375a154a1a671403161a993a853a85198a098a697a385619495a397a1 box17503_12_gram831_run16_eq (run_from_eq row17503Orientation.signs 8 27 0xa09880a5a0855043506240a1608165718690612061a960a953a8a0969076a3856084605275a154a1a6718671657161a953a85198a38595a3504375a154a1a671403161a993a8 box17503_12_gram831_run24_eq (run_from_eq row17503Orientation.signs 8 19 0xa09880a5a0855043506240a1608165718690612061a960a953a8a0969076a3856084605275a154a1a6718671657161a953a85198a385 box17503_12_gram831_run32_eq (run_from_eq row17503Orientation.signs 8 11 0xa09880a5a0855043506240a1608165718690612061a960a953a8a0969076a3856084605275a1 box17503_12_gram831_run40_eq (run_from_eq row17503Orientation.signs 8 3 0xa09880a5a0855043506240a1608165718690612061a9 box17503_12_gram831_run48_eq (box17503_12_gram831_run56_eq)))))))

def box17503_12_gram831 : Tree 11 := .close 59 0xa09880a5a0855043506240a1608165718690612061a960a953a8a0969076a3856084605275a154a1a6718671657161a953a85198a38595a3504375a154a1a671403161a993a853a85198a098a697a385619495a397a193814381a371a941703164a995a853a891a851a8718387a184a140a1a081a980
private theorem box17503_12_gram831_checked : box17503_12_gram831.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram830_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram831_run (by decide +kernel)

private def box17503_12_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram830_right.bind (run row17503Orientation.signs 4 0x53a854a195a851a8))).map Grid.toRows)
private def box17503_12_gram832_run0 : Option (Grid 11) := box17503_12_gram832_run0Rows.map Grid.ofRows
private theorem box17503_12_gram832_run0_eq : (box17503_12_gram830_right.bind (run row17503Orientation.signs 4 0x53a854a195a851a8)) = box17503_12_gram832_run0 := by decide +kernel

private theorem box17503_12_gram832_run : box17503_12_gram830_right.bind (run row17503Orientation.signs 4 0x53a854a195a851a8) = box17503_12_gram832_run0 :=
  box17503_12_gram832_run0_eq

private def box17503_12_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram832_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram832_left : Option (Grid 11) := box17503_12_gram832_leftRows.map Grid.ofRows
private theorem box17503_12_gram832_left_eq : splitChild? row17503Orientation.signs box17503_12_gram832_run0 0 0 1 8 (139477666303064) false = box17503_12_gram832_left := by decide +kernel

private def box17503_12_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram832_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram832_right : Option (Grid 11) := box17503_12_gram832_rightRows.map Grid.ofRows
private theorem box17503_12_gram832_right_eq : splitChild? row17503Orientation.signs box17503_12_gram832_run0 0 0 1 8 (139477666303064) true = box17503_12_gram832_right := by decide +kernel

private def box17503_12_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram832_left.bind (run row17503Orientation.signs 4 0xa041908140818031))).map Grid.toRows)
private def box17503_12_gram833_run0 : Option (Grid 11) := box17503_12_gram833_run0Rows.map Grid.ofRows
private theorem box17503_12_gram833_run0_eq : (box17503_12_gram832_left.bind (run row17503Orientation.signs 4 0xa041908140818031)) = box17503_12_gram833_run0 := by decide +kernel

private theorem box17503_12_gram833_run : box17503_12_gram832_left.bind (run row17503Orientation.signs 4 0xa041908140818031) = box17503_12_gram833_run0 :=
  box17503_12_gram833_run0_eq

private def box17503_12_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram833_run0 0 0 8 10 (-156310979914503) false).map Grid.toRows)
private def box17503_12_gram833_left : Option (Grid 11) := box17503_12_gram833_leftRows.map Grid.ofRows
private theorem box17503_12_gram833_left_eq : splitChild? row17503Orientation.signs box17503_12_gram833_run0 0 0 8 10 (-156310979914503) false = box17503_12_gram833_left := by decide +kernel

private def box17503_12_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram833_run0 0 0 8 10 (-156310979914503) true).map Grid.toRows)
private def box17503_12_gram833_right : Option (Grid 11) := box17503_12_gram833_rightRows.map Grid.ofRows
private theorem box17503_12_gram833_right_eq : splitChild? row17503Orientation.signs box17503_12_gram833_run0 0 0 8 10 (-156310979914503) true = box17503_12_gram833_right := by decide +kernel

private def box17503_12_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram833_left.bind (run row17503Orientation.signs 8 0x21a77296927692a172a1a251218051a85198954397a154a19381438121a095a853a891a851a8a385718387a184a1a381a081))).map Grid.toRows)
private def box17503_12_gram834_run0 : Option (Grid 11) := box17503_12_gram834_run0Rows.map Grid.ofRows
private theorem box17503_12_gram834_run0_eq : (box17503_12_gram833_left.bind (run row17503Orientation.signs 8 0x21a77296927692a172a1a251218051a85198954397a154a19381438121a095a853a891a851a8a385718387a184a1a381a081)) = box17503_12_gram834_run0 := by decide +kernel

private def box17503_12_gram834_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram834_run0.bind (run row17503Orientation.signs 8 0x21a77296927692a172a1a251218051a85198954397a154a19381438121a095a853a8))).map Grid.toRows)
private def box17503_12_gram834_run8 : Option (Grid 11) := box17503_12_gram834_run8Rows.map Grid.ofRows
private theorem box17503_12_gram834_run8_eq : (box17503_12_gram834_run0.bind (run row17503Orientation.signs 8 0x21a77296927692a172a1a251218051a85198954397a154a19381438121a095a853a8)) = box17503_12_gram834_run8 := by decide +kernel

private def box17503_12_gram834_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram834_run8.bind (run row17503Orientation.signs 8 0x21a77296927692a172a1a251218051a85198))).map Grid.toRows)
private def box17503_12_gram834_run16 : Option (Grid 11) := box17503_12_gram834_run16Rows.map Grid.ofRows
private theorem box17503_12_gram834_run16_eq : (box17503_12_gram834_run8.bind (run row17503Orientation.signs 8 0x21a77296927692a172a1a251218051a85198)) = box17503_12_gram834_run16 := by decide +kernel

private def box17503_12_gram834_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram834_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_12_gram834_run24 : Option (Grid 11) := box17503_12_gram834_run24Rows.map Grid.ofRows
private theorem box17503_12_gram834_run24_eq : (box17503_12_gram834_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_12_gram834_run24 := by decide +kernel

private theorem box17503_12_gram834_run : box17503_12_gram833_left.bind (run row17503Orientation.signs 25 0x21a77296927692a172a1a251218051a85198954397a154a19381438121a095a853a891a851a8a385718387a184a1a381a081) = box17503_12_gram834_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a77296927692a172a1a251218051a85198954397a154a19381438121a095a853a891a851a8a385718387a184a1a381a081 box17503_12_gram834_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a77296927692a172a1a251218051a85198954397a154a19381438121a095a853a8 box17503_12_gram834_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296927692a172a1a251218051a85198 box17503_12_gram834_run16_eq (box17503_12_gram834_run24_eq)))

def box17503_12_gram834 : Tree 11 := .close 25 0x21a77296927692a172a1a251218051a85198954397a154a19381438121a095a853a891a851a8a385718387a184a1a381a081
private theorem box17503_12_gram834_checked : box17503_12_gram834.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram833_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram834_run (by decide +kernel)

private def box17503_12_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram833_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285725182a021a0a980512075a851a850a887a1a381a081))).map Grid.toRows)
private def box17503_12_gram835_run0 : Option (Grid 11) := box17503_12_gram835_run0Rows.map Grid.ofRows
private theorem box17503_12_gram835_run0_eq : (box17503_12_gram833_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285725182a021a0a980512075a851a850a887a1a381a081)) = box17503_12_gram835_run0 := by decide +kernel

private def box17503_12_gram835_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram835_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285725182a021a0))).map Grid.toRows)
private def box17503_12_gram835_run8 : Option (Grid 11) := box17503_12_gram835_run8Rows.map Grid.ofRows
private theorem box17503_12_gram835_run8_eq : (box17503_12_gram835_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285725182a021a0)) = box17503_12_gram835_run8 := by decide +kernel

private def box17503_12_gram835_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram835_run8.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_12_gram835_run16 : Option (Grid 11) := box17503_12_gram835_run16Rows.map Grid.ofRows
private theorem box17503_12_gram835_run16_eq : (box17503_12_gram835_run8.bind (run row17503Orientation.signs 1 0x3120)) = box17503_12_gram835_run16 := by decide +kernel

private theorem box17503_12_gram835_run : box17503_12_gram833_right.bind (run row17503Orientation.signs 17 0x312021a932a8927682a5a285725182a021a0a980512075a851a850a887a1a381a081) = box17503_12_gram835_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x312021a932a8927682a5a285725182a021a0a980512075a851a850a887a1a381a081 box17503_12_gram835_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x312021a932a8927682a5a285725182a021a0 box17503_12_gram835_run8_eq (box17503_12_gram835_run16_eq))

def box17503_12_gram835 : Tree 11 := .close 17 0x312021a932a8927682a5a285725182a021a0a980512075a851a850a887a1a381a081
private theorem box17503_12_gram835_checked : box17503_12_gram835.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram833_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram835_run (by decide +kernel)

def box17503_12_gram833 : Tree 11 := .split 4 0xa041908140818031 8 10 (-156310979914503) box17503_12_gram834 box17503_12_gram835
private theorem box17503_12_gram833_checked : box17503_12_gram833.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram832_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram833_run box17503_12_gram833_left_eq box17503_12_gram833_right_eq box17503_12_gram834_checked box17503_12_gram835_checked

private def box17503_12_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram832_right.bind (run row17503Orientation.signs 8 0x9062605292a16081657121a08690612061a9a09692769076605275a1a67186716571725151986194954375a154a164a961a953a85198a69795a397a193814381a371a941703121a091a851a850a8a0987183504387a184a14381a081908140818031))).map Grid.toRows)
private def box17503_12_gram836_run0 : Option (Grid 11) := box17503_12_gram836_run0Rows.map Grid.ofRows
private theorem box17503_12_gram836_run0_eq : (box17503_12_gram832_right.bind (run row17503Orientation.signs 8 0x9062605292a16081657121a08690612061a9a09692769076605275a1a67186716571725151986194954375a154a164a961a953a85198a69795a397a193814381a371a941703121a091a851a850a8a0987183504387a184a14381a081908140818031)) = box17503_12_gram836_run0 := by decide +kernel

private def box17503_12_gram836_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram836_run0.bind (run row17503Orientation.signs 8 0x9062605292a16081657121a08690612061a9a09692769076605275a1a67186716571725151986194954375a154a164a961a953a85198a69795a397a193814381a371a941703121a091a851a850a8a0987183))).map Grid.toRows)
private def box17503_12_gram836_run8 : Option (Grid 11) := box17503_12_gram836_run8Rows.map Grid.ofRows
private theorem box17503_12_gram836_run8_eq : (box17503_12_gram836_run0.bind (run row17503Orientation.signs 8 0x9062605292a16081657121a08690612061a9a09692769076605275a1a67186716571725151986194954375a154a164a961a953a85198a69795a397a193814381a371a941703121a091a851a850a8a0987183)) = box17503_12_gram836_run8 := by decide +kernel

private def box17503_12_gram836_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram836_run8.bind (run row17503Orientation.signs 8 0x9062605292a16081657121a08690612061a9a09692769076605275a1a67186716571725151986194954375a154a164a961a953a85198a69795a397a193814381a371))).map Grid.toRows)
private def box17503_12_gram836_run16 : Option (Grid 11) := box17503_12_gram836_run16Rows.map Grid.ofRows
private theorem box17503_12_gram836_run16_eq : (box17503_12_gram836_run8.bind (run row17503Orientation.signs 8 0x9062605292a16081657121a08690612061a9a09692769076605275a1a67186716571725151986194954375a154a164a961a953a85198a69795a397a193814381a371)) = box17503_12_gram836_run16 := by decide +kernel

private def box17503_12_gram836_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram836_run16.bind (run row17503Orientation.signs 8 0x9062605292a16081657121a08690612061a9a09692769076605275a1a67186716571725151986194954375a154a164a961a9))).map Grid.toRows)
private def box17503_12_gram836_run24 : Option (Grid 11) := box17503_12_gram836_run24Rows.map Grid.ofRows
private theorem box17503_12_gram836_run24_eq : (box17503_12_gram836_run16.bind (run row17503Orientation.signs 8 0x9062605292a16081657121a08690612061a9a09692769076605275a1a67186716571725151986194954375a154a164a961a9)) = box17503_12_gram836_run24 := by decide +kernel

private def box17503_12_gram836_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram836_run24.bind (run row17503Orientation.signs 8 0x9062605292a16081657121a08690612061a9a09692769076605275a1a67186716571))).map Grid.toRows)
private def box17503_12_gram836_run32 : Option (Grid 11) := box17503_12_gram836_run32Rows.map Grid.ofRows
private theorem box17503_12_gram836_run32_eq : (box17503_12_gram836_run24.bind (run row17503Orientation.signs 8 0x9062605292a16081657121a08690612061a9a09692769076605275a1a67186716571)) = box17503_12_gram836_run32 := by decide +kernel

private def box17503_12_gram836_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram836_run32.bind (run row17503Orientation.signs 8 0x9062605292a16081657121a08690612061a9))).map Grid.toRows)
private def box17503_12_gram836_run40 : Option (Grid 11) := box17503_12_gram836_run40Rows.map Grid.ofRows
private theorem box17503_12_gram836_run40_eq : (box17503_12_gram836_run32.bind (run row17503Orientation.signs 8 0x9062605292a16081657121a08690612061a9)) = box17503_12_gram836_run40 := by decide +kernel

private def box17503_12_gram836_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram836_run40.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_12_gram836_run48 : Option (Grid 11) := box17503_12_gram836_run48Rows.map Grid.ofRows
private theorem box17503_12_gram836_run48_eq : (box17503_12_gram836_run40.bind (run row17503Orientation.signs 1 0x9062)) = box17503_12_gram836_run48 := by decide +kernel

private theorem box17503_12_gram836_run : box17503_12_gram832_right.bind (run row17503Orientation.signs 49 0x9062605292a16081657121a08690612061a9a09692769076605275a1a67186716571725151986194954375a154a164a961a953a85198a69795a397a193814381a371a941703121a091a851a850a8a0987183504387a184a14381a081908140818031) = box17503_12_gram836_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x9062605292a16081657121a08690612061a9a09692769076605275a1a67186716571725151986194954375a154a164a961a953a85198a69795a397a193814381a371a941703121a091a851a850a8a0987183504387a184a14381a081908140818031 box17503_12_gram836_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x9062605292a16081657121a08690612061a9a09692769076605275a1a67186716571725151986194954375a154a164a961a953a85198a69795a397a193814381a371a941703121a091a851a850a8a0987183 box17503_12_gram836_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x9062605292a16081657121a08690612061a9a09692769076605275a1a67186716571725151986194954375a154a164a961a953a85198a69795a397a193814381a371 box17503_12_gram836_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x9062605292a16081657121a08690612061a9a09692769076605275a1a67186716571725151986194954375a154a164a961a9 box17503_12_gram836_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x9062605292a16081657121a08690612061a9a09692769076605275a1a67186716571 box17503_12_gram836_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x9062605292a16081657121a08690612061a9 box17503_12_gram836_run40_eq (box17503_12_gram836_run48_eq))))))

def box17503_12_gram836 : Tree 11 := .close 49 0x9062605292a16081657121a08690612061a9a09692769076605275a1a67186716571725151986194954375a154a164a961a953a85198a69795a397a193814381a371a941703121a091a851a850a8a0987183504387a184a14381a081908140818031
private theorem box17503_12_gram836_checked : box17503_12_gram836.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram832_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram836_run (by decide +kernel)

def box17503_12_gram832 : Tree 11 := .split 4 0x53a854a195a851a8 1 8 (139477666303064) box17503_12_gram833 box17503_12_gram836
private theorem box17503_12_gram832_checked : box17503_12_gram832.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram830_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram832_run box17503_12_gram832_left_eq box17503_12_gram832_right_eq box17503_12_gram833_checked box17503_12_gram836_checked

def box17503_12_gram830 : Tree 11 := .split 2 0x97a1a371 8 10 (-162524551325044) box17503_12_gram831 box17503_12_gram832
private theorem box17503_12_gram830_checked : box17503_12_gram830.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram829_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram830_run box17503_12_gram830_left_eq box17503_12_gram830_right_eq box17503_12_gram831_checked box17503_12_gram832_checked

private def box17503_12_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram829_right.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9504375a1a6715198619495a354a3403164a961a953a8a697a38597a154a1938143819081a371a941703175a891a851a891a4718387a184a1a081))).map Grid.toRows)
private def box17503_12_gram837_run0 : Option (Grid 11) := box17503_12_gram837_run0Rows.map Grid.ofRows
private theorem box17503_12_gram837_run0_eq : (box17503_12_gram829_right.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9504375a1a6715198619495a354a3403164a961a953a8a697a38597a154a1938143819081a371a941703175a891a851a891a4718387a184a1a081)) = box17503_12_gram837_run0 := by decide +kernel

private def box17503_12_gram837_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram837_run0.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9504375a1a6715198619495a354a3403164a961a953a8a697a38597a154a1938143819081a371a9417031))).map Grid.toRows)
private def box17503_12_gram837_run8 : Option (Grid 11) := box17503_12_gram837_run8Rows.map Grid.ofRows
private theorem box17503_12_gram837_run8_eq : (box17503_12_gram837_run0.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9504375a1a6715198619495a354a3403164a961a953a8a697a38597a154a1938143819081a371a9417031)) = box17503_12_gram837_run8 := by decide +kernel

private def box17503_12_gram837_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram837_run8.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9504375a1a6715198619495a354a3403164a961a953a8a697a385))).map Grid.toRows)
private def box17503_12_gram837_run16 : Option (Grid 11) := box17503_12_gram837_run16Rows.map Grid.ofRows
private theorem box17503_12_gram837_run16_eq : (box17503_12_gram837_run8.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9504375a1a6715198619495a354a3403164a961a953a8a697a385)) = box17503_12_gram837_run16 := by decide +kernel

private def box17503_12_gram837_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram837_run16.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9504375a1a67151986194))).map Grid.toRows)
private def box17503_12_gram837_run24 : Option (Grid 11) := box17503_12_gram837_run24Rows.map Grid.ofRows
private theorem box17503_12_gram837_run24_eq : (box17503_12_gram837_run16.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9504375a1a67151986194)) = box17503_12_gram837_run24 := by decide +kernel

private def box17503_12_gram837_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram837_run24.bind (run row17503Orientation.signs 2 0x61a9a671))).map Grid.toRows)
private def box17503_12_gram837_run32 : Option (Grid 11) := box17503_12_gram837_run32Rows.map Grid.ofRows
private theorem box17503_12_gram837_run32_eq : (box17503_12_gram837_run24.bind (run row17503Orientation.signs 2 0x61a9a671)) = box17503_12_gram837_run32 := by decide +kernel

private theorem box17503_12_gram837_run : box17503_12_gram829_right.bind (run row17503Orientation.signs 34 0x61a9a67161a9a67161a9504375a1a6715198619495a354a3403164a961a953a8a697a38597a154a1938143819081a371a941703175a891a851a891a4718387a184a1a081) = box17503_12_gram837_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x61a9a67161a9a67161a9504375a1a6715198619495a354a3403164a961a953a8a697a38597a154a1938143819081a371a941703175a891a851a891a4718387a184a1a081 box17503_12_gram837_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x61a9a67161a9a67161a9504375a1a6715198619495a354a3403164a961a953a8a697a38597a154a1938143819081a371a9417031 box17503_12_gram837_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x61a9a67161a9a67161a9504375a1a6715198619495a354a3403164a961a953a8a697a385 box17503_12_gram837_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x61a9a67161a9a67161a9504375a1a67151986194 box17503_12_gram837_run24_eq (box17503_12_gram837_run32_eq))))

private def box17503_12_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram837_run32 0 0 8 10 (-162524551325044) false).map Grid.toRows)
private def box17503_12_gram837_left : Option (Grid 11) := box17503_12_gram837_leftRows.map Grid.ofRows
private theorem box17503_12_gram837_left_eq : splitChild? row17503Orientation.signs box17503_12_gram837_run32 0 0 8 10 (-162524551325044) false = box17503_12_gram837_left := by decide +kernel

private def box17503_12_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram837_run32 0 0 8 10 (-162524551325044) true).map Grid.toRows)
private def box17503_12_gram837_right : Option (Grid 11) := box17503_12_gram837_rightRows.map Grid.ofRows
private theorem box17503_12_gram837_right_eq : splitChild? row17503Orientation.signs box17503_12_gram837_run32 0 0 8 10 (-162524551325044) true = box17503_12_gram837_right := by decide +kernel

private def box17503_12_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram837_left.bind (run row17503Orientation.signs 8 0x605260a1a671657161a991a851a850a8a098718387a1a981a081a671))).map Grid.toRows)
private def box17503_12_gram838_run0 : Option (Grid 11) := box17503_12_gram838_run0Rows.map Grid.ofRows
private theorem box17503_12_gram838_run0_eq : (box17503_12_gram837_left.bind (run row17503Orientation.signs 8 0x605260a1a671657161a991a851a850a8a098718387a1a981a081a671)) = box17503_12_gram838_run0 := by decide +kernel

private def box17503_12_gram838_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram838_run0.bind (run row17503Orientation.signs 6 0x605260a1a671657161a991a8))).map Grid.toRows)
private def box17503_12_gram838_run8 : Option (Grid 11) := box17503_12_gram838_run8Rows.map Grid.ofRows
private theorem box17503_12_gram838_run8_eq : (box17503_12_gram838_run0.bind (run row17503Orientation.signs 6 0x605260a1a671657161a991a8)) = box17503_12_gram838_run8 := by decide +kernel

private theorem box17503_12_gram838_run : box17503_12_gram837_left.bind (run row17503Orientation.signs 14 0x605260a1a671657161a991a851a850a8a098718387a1a981a081a671) = box17503_12_gram838_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x605260a1a671657161a991a851a850a8a098718387a1a981a081a671 box17503_12_gram838_run0_eq (box17503_12_gram838_run8_eq)

def box17503_12_gram838 : Tree 11 := .close 14 0x605260a1a671657161a991a851a850a8a098718387a1a981a081a671
private theorem box17503_12_gram838_checked : box17503_12_gram838.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram837_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram838_run (by decide +kernel)

private def box17503_12_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram837_right.bind (run row17503Orientation.signs 8 0x1094405390625062605254a192a140a16081657121a0869086306130a21063a960a953a850a8a0969076a3856052657161a951a850a8a098a671))).map Grid.toRows)
private def box17503_12_gram839_run0 : Option (Grid 11) := box17503_12_gram839_run0Rows.map Grid.ofRows
private theorem box17503_12_gram839_run0_eq : (box17503_12_gram837_right.bind (run row17503Orientation.signs 8 0x1094405390625062605254a192a140a16081657121a0869086306130a21063a960a953a850a8a0969076a3856052657161a951a850a8a098a671)) = box17503_12_gram839_run0 := by decide +kernel

private def box17503_12_gram839_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram839_run0.bind (run row17503Orientation.signs 8 0x1094405390625062605254a192a140a16081657121a0869086306130a21063a960a953a850a8a0969076))).map Grid.toRows)
private def box17503_12_gram839_run8 : Option (Grid 11) := box17503_12_gram839_run8Rows.map Grid.ofRows
private theorem box17503_12_gram839_run8_eq : (box17503_12_gram839_run0.bind (run row17503Orientation.signs 8 0x1094405390625062605254a192a140a16081657121a0869086306130a21063a960a953a850a8a0969076)) = box17503_12_gram839_run8 := by decide +kernel

private def box17503_12_gram839_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram839_run8.bind (run row17503Orientation.signs 8 0x1094405390625062605254a192a140a16081657121a086908630))).map Grid.toRows)
private def box17503_12_gram839_run16 : Option (Grid 11) := box17503_12_gram839_run16Rows.map Grid.ofRows
private theorem box17503_12_gram839_run16_eq : (box17503_12_gram839_run8.bind (run row17503Orientation.signs 8 0x1094405390625062605254a192a140a16081657121a086908630)) = box17503_12_gram839_run16 := by decide +kernel

private def box17503_12_gram839_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram839_run16.bind (run row17503Orientation.signs 5 0x10944053906250626052))).map Grid.toRows)
private def box17503_12_gram839_run24 : Option (Grid 11) := box17503_12_gram839_run24Rows.map Grid.ofRows
private theorem box17503_12_gram839_run24_eq : (box17503_12_gram839_run16.bind (run row17503Orientation.signs 5 0x10944053906250626052)) = box17503_12_gram839_run24 := by decide +kernel

private theorem box17503_12_gram839_run : box17503_12_gram837_right.bind (run row17503Orientation.signs 29 0x1094405390625062605254a192a140a16081657121a0869086306130a21063a960a953a850a8a0969076a3856052657161a951a850a8a098a671) = box17503_12_gram839_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x1094405390625062605254a192a140a16081657121a0869086306130a21063a960a953a850a8a0969076a3856052657161a951a850a8a098a671 box17503_12_gram839_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x1094405390625062605254a192a140a16081657121a0869086306130a21063a960a953a850a8a0969076 box17503_12_gram839_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x1094405390625062605254a192a140a16081657121a086908630 box17503_12_gram839_run16_eq (box17503_12_gram839_run24_eq)))

def box17503_12_gram839 : Tree 11 := .close 29 0x1094405390625062605254a192a140a16081657121a0869086306130a21063a960a953a850a8a0969076a3856052657161a951a850a8a098a671
private theorem box17503_12_gram839_checked : box17503_12_gram839.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram837_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram839_run (by decide +kernel)

def box17503_12_gram837 : Tree 11 := .split 34 0x61a9a67161a9a67161a9504375a1a6715198619495a354a3403164a961a953a8a697a38597a154a1938143819081a371a941703175a891a851a891a4718387a184a1a081 8 10 (-162524551325044) box17503_12_gram838 box17503_12_gram839
private theorem box17503_12_gram837_checked : box17503_12_gram837.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram829_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram837_run box17503_12_gram837_left_eq box17503_12_gram837_right_eq box17503_12_gram838_checked box17503_12_gram839_checked

def box17503_12_gram829 : Tree 11 := .split 9 0x908190a1a941903191a8718387a1a0818031 1 10 (112815980040712) box17503_12_gram830 box17503_12_gram837
private theorem box17503_12_gram829_checked : box17503_12_gram829.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram813_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram829_run box17503_12_gram829_left_eq box17503_12_gram829_right_eq box17503_12_gram830_checked box17503_12_gram837_checked

def box17503_12_gram813 : Tree 11 := .split 4 0x82a5a28591a882a5 1 8 (127412003606019) box17503_12_gram814 box17503_12_gram829
private theorem box17503_12_gram813_checked : box17503_12_gram813.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram807_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram813_run box17503_12_gram813_left_eq box17503_12_gram813_right_eq box17503_12_gram814_checked box17503_12_gram829_checked

def box17503_12_gram807 : Tree 11 := .split 1 0x84a1 8 10 (-174951694146126) box17503_12_gram808 box17503_12_gram813
theorem box17503_12_gram807_checked : box17503_12_gram807.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram806_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram807_run box17503_12_gram807_left_eq box17503_12_gram807_right_eq box17503_12_gram808_checked box17503_12_gram813_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
