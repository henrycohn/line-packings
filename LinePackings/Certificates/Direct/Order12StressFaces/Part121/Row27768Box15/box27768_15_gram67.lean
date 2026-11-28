module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box15.Bounds

/-! # Gram checks for row 27768 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram55_right.bind (run row27768Orientation.signs 5 0x732173a1a25142515210))).map Grid.toRows)
private def box27768_15_gram67_run0 : Option (Grid 12) := box27768_15_gram67_run0Rows.map Grid.ofRows
private theorem box27768_15_gram67_run0_eq : (box27768_15_gram55_right.bind (run row27768Orientation.signs 5 0x732173a1a25142515210)) = box27768_15_gram67_run0 := by decide +kernel

private theorem box27768_15_gram67_run : box27768_15_gram55_right.bind (run row27768Orientation.signs 5 0x732173a1a25142515210) = box27768_15_gram67_run0 :=
  box27768_15_gram67_run0_eq

private def box27768_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram67_run0 0 0 0 5 (100700967484893) false).map Grid.toRows)
private def box27768_15_gram67_left : Option (Grid 12) := box27768_15_gram67_leftRows.map Grid.ofRows
private theorem box27768_15_gram67_left_eq : splitChild? row27768Orientation.signs box27768_15_gram67_run0 0 0 0 5 (100700967484893) false = box27768_15_gram67_left := by decide +kernel

private def box27768_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram67_run0 0 0 0 5 (100700967484893) true).map Grid.toRows)
private def box27768_15_gram67_right : Option (Grid 12) := box27768_15_gram67_rightRows.map Grid.ofRows
private theorem box27768_15_gram67_right_eq : splitChild? row27768Orientation.signs box27768_15_gram67_run0 0 0 0 5 (100700967484893) true = box27768_15_gram67_right := by decide +kernel

private def box27768_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram67_left.bind (run row27768Orientation.signs 23 0x873282a1a27171949154975375329150954073207094975390537532954073207094975390537532405153215210))).map Grid.toRows)
private def box27768_15_gram68_run0 : Option (Grid 12) := box27768_15_gram68_run0Rows.map Grid.ofRows
private theorem box27768_15_gram68_run0_eq : (box27768_15_gram67_left.bind (run row27768Orientation.signs 23 0x873282a1a27171949154975375329150954073207094975390537532954073207094975390537532405153215210)) = box27768_15_gram68_run0 := by decide +kernel

private theorem box27768_15_gram68_run : box27768_15_gram67_left.bind (run row27768Orientation.signs 23 0x873282a1a27171949154975375329150954073207094975390537532954073207094975390537532405153215210) = box27768_15_gram68_run0 :=
  box27768_15_gram68_run0_eq

private def box27768_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram68_run0 0 0 0 5 (90188265920757) false).map Grid.toRows)
private def box27768_15_gram68_left : Option (Grid 12) := box27768_15_gram68_leftRows.map Grid.ofRows
private theorem box27768_15_gram68_left_eq : splitChild? row27768Orientation.signs box27768_15_gram68_run0 0 0 0 5 (90188265920757) false = box27768_15_gram68_left := by decide +kernel

private def box27768_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram68_run0 0 0 0 5 (90188265920757) true).map Grid.toRows)
private def box27768_15_gram68_right : Option (Grid 12) := box27768_15_gram68_rightRows.map Grid.ofRows
private theorem box27768_15_gram68_right_eq : splitChild? row27768Orientation.signs box27768_15_gram68_run0 0 0 0 5 (90188265920757) true = box27768_15_gram68_right := by decide +kernel

private def box27768_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram68_left.bind (run row27768Orientation.signs 32 0x52b6b28382b1b14082b6b265b065b593b193b283867382737642b34287a17321b490b496b29671949154b032965063504350915096409540b264975392539053b06260526042405142314350954053105210))).map Grid.toRows)
private def box27768_15_gram69_run0 : Option (Grid 12) := box27768_15_gram69_run0Rows.map Grid.ofRows
private theorem box27768_15_gram69_run0_eq : (box27768_15_gram68_left.bind (run row27768Orientation.signs 32 0x52b6b28382b1b14082b6b265b065b593b193b283867382737642b34287a17321b490b496b29671949154b032965063504350915096409540b264975392539053b06260526042405142314350954053105210)) = box27768_15_gram69_run0 := by decide +kernel

private def box27768_15_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram69_run0.bind (run row27768Orientation.signs 9 0x52b6b28382b1b14082b6b265b065b593b193))).map Grid.toRows)
private def box27768_15_gram69_run32 : Option (Grid 12) := box27768_15_gram69_run32Rows.map Grid.ofRows
private theorem box27768_15_gram69_run32_eq : (box27768_15_gram69_run0.bind (run row27768Orientation.signs 9 0x52b6b28382b1b14082b6b265b065b593b193)) = box27768_15_gram69_run32 := by decide +kernel

private theorem box27768_15_gram69_run : box27768_15_gram68_left.bind (run row27768Orientation.signs 41 0x52b6b28382b1b14082b6b265b065b593b193b283867382737642b34287a17321b490b496b29671949154b032965063504350915096409540b264975392539053b06260526042405142314350954053105210) = box27768_15_gram69_run32 :=
  run_from_eq row27768Orientation.signs 32 9 0x52b6b28382b1b14082b6b265b065b593b193b283867382737642b34287a17321b490b496b29671949154b032965063504350915096409540b264975392539053b06260526042405142314350954053105210 box27768_15_gram69_run0_eq (box27768_15_gram69_run32_eq)

def box27768_15_gram69 : Tree 12 := .close 41 0x52b6b28382b1b14082b6b265b065b593b193b283867382737642b34287a17321b490b496b29671949154b032965063504350915096409540b264975392539053b06260526042405142314350954053105210
private theorem box27768_15_gram69_checked : box27768_15_gram69.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram68_left = true :=
  Tree.checkToFrom_close_eq box27768_15_gram69_run (by decide +kernel)

private def box27768_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram68_right.bind (run row27768Orientation.signs 32 0x65325321215063b9b3a852b6ba6596b4b593b2838273a653b34287a1a3217321b4909650954064b982b6b496b29671949154867392539053b0627642b03287a1a27173219650645063504350964095407194b264975390536052604242514051423143509150954053105210))).map Grid.toRows)
private def box27768_15_gram70_run0 : Option (Grid 12) := box27768_15_gram70_run0Rows.map Grid.ofRows
private theorem box27768_15_gram70_run0_eq : (box27768_15_gram68_right.bind (run row27768Orientation.signs 32 0x65325321215063b9b3a852b6ba6596b4b593b2838273a653b34287a1a3217321b4909650954064b982b6b496b29671949154867392539053b0627642b03287a1a27173219650645063504350964095407194b264975390536052604242514051423143509150954053105210)) = box27768_15_gram70_run0 := by decide +kernel

private def box27768_15_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram70_run0.bind (run row27768Orientation.signs 22 0x65325321215063b9b3a852b6ba6596b4b593b2838273a653b34287a1a3217321b4909650954064b982b6b496))).map Grid.toRows)
private def box27768_15_gram70_run32 : Option (Grid 12) := box27768_15_gram70_run32Rows.map Grid.ofRows
private theorem box27768_15_gram70_run32_eq : (box27768_15_gram70_run0.bind (run row27768Orientation.signs 22 0x65325321215063b9b3a852b6ba6596b4b593b2838273a653b34287a1a3217321b4909650954064b982b6b496)) = box27768_15_gram70_run32 := by decide +kernel

private theorem box27768_15_gram70_run : box27768_15_gram68_right.bind (run row27768Orientation.signs 54 0x65325321215063b9b3a852b6ba6596b4b593b2838273a653b34287a1a3217321b4909650954064b982b6b496b29671949154867392539053b0627642b03287a1a27173219650645063504350964095407194b264975390536052604242514051423143509150954053105210) = box27768_15_gram70_run32 :=
  run_from_eq row27768Orientation.signs 32 22 0x65325321215063b9b3a852b6ba6596b4b593b2838273a653b34287a1a3217321b4909650954064b982b6b496b29671949154867392539053b0627642b03287a1a27173219650645063504350964095407194b264975390536052604242514051423143509150954053105210 box27768_15_gram70_run0_eq (box27768_15_gram70_run32_eq)

def box27768_15_gram70 : Tree 12 := .close 54 0x65325321215063b9b3a852b6ba6596b4b593b2838273a653b34287a1a3217321b4909650954064b982b6b496b29671949154867392539053b0627642b03287a1a27173219650645063504350964095407194b264975390536052604242514051423143509150954053105210
private theorem box27768_15_gram70_checked : box27768_15_gram70.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram68_right = true :=
  Tree.checkToFrom_close_eq box27768_15_gram70_run (by decide +kernel)

def box27768_15_gram68 : Tree 12 := .split 23 0x873282a1a27171949154975375329150954073207094975390537532954073207094975390537532405153215210 0 5 (90188265920757) box27768_15_gram69 box27768_15_gram70
private theorem box27768_15_gram68_checked : box27768_15_gram68.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram67_left = true :=
  Tree.checkToFrom_split_eq box27768_15_gram68_run box27768_15_gram68_left_eq box27768_15_gram68_right_eq box27768_15_gram69_checked box27768_15_gram70_checked

private def box27768_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram67_right.bind (run row27768Orientation.signs 22 0x90539540a4757154a054905375328271a321a0217320a47570949753605260427532a2514251405153105210))).map Grid.toRows)
private def box27768_15_gram71_run0 : Option (Grid 12) := box27768_15_gram71_run0Rows.map Grid.ofRows
private theorem box27768_15_gram71_run0_eq : (box27768_15_gram67_right.bind (run row27768Orientation.signs 22 0x90539540a4757154a054905375328271a321a0217320a47570949753605260427532a2514251405153105210)) = box27768_15_gram71_run0 := by decide +kernel

private theorem box27768_15_gram71_run : box27768_15_gram67_right.bind (run row27768Orientation.signs 22 0x90539540a4757154a054905375328271a321a0217320a47570949753605260427532a2514251405153105210) = box27768_15_gram71_run0 :=
  box27768_15_gram71_run0_eq

private def box27768_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram71_run0 0 0 0 5 (111213669049029) false).map Grid.toRows)
private def box27768_15_gram71_left : Option (Grid 12) := box27768_15_gram71_leftRows.map Grid.ofRows
private theorem box27768_15_gram71_left_eq : splitChild? row27768Orientation.signs box27768_15_gram71_run0 0 0 0 5 (111213669049029) false = box27768_15_gram71_left := by decide +kernel

private def box27768_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram71_run0 0 0 0 5 (111213669049029) true).map Grid.toRows)
private def box27768_15_gram71_right : Option (Grid 12) := box27768_15_gram71_rightRows.map Grid.ofRows
private theorem box27768_15_gram71_right_eq : splitChild? row27768Orientation.signs box27768_15_gram71_run0 0 0 0 5 (111213669049029) true = box27768_15_gram71_right := by decide +kernel

private def box27768_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram71_left.bind (run row27768Orientation.signs 32 0x653263b9b3a852b6ba65b593b243b342b490965096409540b496b296a65392539053b062b0329650645063504350964095409053635260526042405142314350954053105210))).map Grid.toRows)
private def box27768_15_gram72_run0 : Option (Grid 12) := box27768_15_gram72_run0Rows.map Grid.ofRows
private theorem box27768_15_gram72_run0_eq : (box27768_15_gram71_left.bind (run row27768Orientation.signs 32 0x653263b9b3a852b6ba65b593b243b342b490965096409540b496b296a65392539053b062b0329650645063504350964095409053635260526042405142314350954053105210)) = box27768_15_gram72_run0 := by decide +kernel

private def box27768_15_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram72_run0.bind (run row27768Orientation.signs 3 0x653263b9b3a8))).map Grid.toRows)
private def box27768_15_gram72_run32 : Option (Grid 12) := box27768_15_gram72_run32Rows.map Grid.ofRows
private theorem box27768_15_gram72_run32_eq : (box27768_15_gram72_run0.bind (run row27768Orientation.signs 3 0x653263b9b3a8)) = box27768_15_gram72_run32 := by decide +kernel

private theorem box27768_15_gram72_run : box27768_15_gram71_left.bind (run row27768Orientation.signs 35 0x653263b9b3a852b6ba65b593b243b342b490965096409540b496b296a65392539053b062b0329650645063504350964095409053635260526042405142314350954053105210) = box27768_15_gram72_run32 :=
  run_from_eq row27768Orientation.signs 32 3 0x653263b9b3a852b6ba65b593b243b342b490965096409540b496b296a65392539053b062b0329650645063504350964095409053635260526042405142314350954053105210 box27768_15_gram72_run0_eq (box27768_15_gram72_run32_eq)

def box27768_15_gram72 : Tree 12 := .close 35 0x653263b9b3a852b6ba65b593b243b342b490965096409540b496b296a65392539053b062b0329650645063504350964095409053635260526042405142314350954053105210
private theorem box27768_15_gram72_checked : box27768_15_gram72.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram71_left = true :=
  Tree.checkToFrom_close_eq box27768_15_gram72_run (by decide +kernel)

private def box27768_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram71_right.bind (run row27768Orientation.signs 32 0x63b9b3a8ba65b5936352b342a321b4909650a640b296a475a065b083527392539053b492b062b3427532803275a182a18271a2517321a0219650a64096409540b496b29671a5a475a175a0658064a653925390537532843275a18271a6218621a321732184a096506450635043509640954071a5a475a175a065a6539053635261526052a042604275328432803282a1a25142514051a621732143506150954053105210))).map Grid.toRows)
private def box27768_15_gram73_run0 : Option (Grid 12) := box27768_15_gram73_run0Rows.map Grid.ofRows
private theorem box27768_15_gram73_run0_eq : (box27768_15_gram71_right.bind (run row27768Orientation.signs 32 0x63b9b3a8ba65b5936352b342a321b4909650a640b296a475a065b083527392539053b492b062b3427532803275a182a18271a2517321a0219650a64096409540b496b29671a5a475a175a0658064a653925390537532843275a18271a6218621a321732184a096506450635043509640954071a5a475a175a065a6539053635261526052a042604275328432803282a1a25142514051a621732143506150954053105210)) = box27768_15_gram73_run0 := by decide +kernel

private def box27768_15_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram73_run0.bind (run row27768Orientation.signs 32 0x63b9b3a8ba65b5936352b342a321b4909650a640b296a475a065b083527392539053b492b062b3427532803275a182a18271a2517321a0219650a64096409540b496b29671a5a475a175a0658064a653925390537532843275a18271a6218621a3217321))).map Grid.toRows)
private def box27768_15_gram73_run32 : Option (Grid 12) := box27768_15_gram73_run32Rows.map Grid.ofRows
private theorem box27768_15_gram73_run32_eq : (box27768_15_gram73_run0.bind (run row27768Orientation.signs 32 0x63b9b3a8ba65b5936352b342a321b4909650a640b296a475a065b083527392539053b492b062b3427532803275a182a18271a2517321a0219650a64096409540b496b29671a5a475a175a0658064a653925390537532843275a18271a6218621a3217321)) = box27768_15_gram73_run32 := by decide +kernel

private def box27768_15_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram73_run32.bind (run row27768Orientation.signs 18 0x63b9b3a8ba65b5936352b342a321b4909650a640b296a475a065b083527392539053b492))).map Grid.toRows)
private def box27768_15_gram73_run64 : Option (Grid 12) := box27768_15_gram73_run64Rows.map Grid.ofRows
private theorem box27768_15_gram73_run64_eq : (box27768_15_gram73_run32.bind (run row27768Orientation.signs 18 0x63b9b3a8ba65b5936352b342a321b4909650a640b296a475a065b083527392539053b492)) = box27768_15_gram73_run64 := by decide +kernel

private theorem box27768_15_gram73_run : box27768_15_gram71_right.bind (run row27768Orientation.signs 82 0x63b9b3a8ba65b5936352b342a321b4909650a640b296a475a065b083527392539053b492b062b3427532803275a182a18271a2517321a0219650a64096409540b496b29671a5a475a175a0658064a653925390537532843275a18271a6218621a321732184a096506450635043509640954071a5a475a175a065a6539053635261526052a042604275328432803282a1a25142514051a621732143506150954053105210) = box27768_15_gram73_run64 :=
  run_from_eq row27768Orientation.signs 32 50 0x63b9b3a8ba65b5936352b342a321b4909650a640b296a475a065b083527392539053b492b062b3427532803275a182a18271a2517321a0219650a64096409540b496b29671a5a475a175a0658064a653925390537532843275a18271a6218621a321732184a096506450635043509640954071a5a475a175a065a6539053635261526052a042604275328432803282a1a25142514051a621732143506150954053105210 box27768_15_gram73_run0_eq (run_from_eq row27768Orientation.signs 32 18 0x63b9b3a8ba65b5936352b342a321b4909650a640b296a475a065b083527392539053b492b062b3427532803275a182a18271a2517321a0219650a64096409540b496b29671a5a475a175a0658064a653925390537532843275a18271a6218621a3217321 box27768_15_gram73_run32_eq (box27768_15_gram73_run64_eq))

def box27768_15_gram73 : Tree 12 := .close 82 0x63b9b3a8ba65b5936352b342a321b4909650a640b296a475a065b083527392539053b492b062b3427532803275a182a18271a2517321a0219650a64096409540b496b29671a5a475a175a0658064a653925390537532843275a18271a6218621a321732184a096506450635043509640954071a5a475a175a065a6539053635261526052a042604275328432803282a1a25142514051a621732143506150954053105210
private theorem box27768_15_gram73_checked : box27768_15_gram73.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box27768_15_gram73_run (by decide +kernel)

def box27768_15_gram71 : Tree 12 := .split 22 0x90539540a4757154a054905375328271a321a0217320a47570949753605260427532a2514251405153105210 0 5 (111213669049029) box27768_15_gram72 box27768_15_gram73
private theorem box27768_15_gram71_checked : box27768_15_gram71.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram67_right = true :=
  Tree.checkToFrom_split_eq box27768_15_gram71_run box27768_15_gram71_left_eq box27768_15_gram71_right_eq box27768_15_gram72_checked box27768_15_gram73_checked

def box27768_15_gram67 : Tree 12 := .split 5 0x732173a1a25142515210 0 5 (100700967484893) box27768_15_gram68 box27768_15_gram71
theorem box27768_15_gram67_checked : box27768_15_gram67.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram55_right = true :=
  Tree.checkToFrom_split_eq box27768_15_gram67_run box27768_15_gram67_left_eq box27768_15_gram67_right_eq box27768_15_gram68_checked box27768_15_gram71_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
