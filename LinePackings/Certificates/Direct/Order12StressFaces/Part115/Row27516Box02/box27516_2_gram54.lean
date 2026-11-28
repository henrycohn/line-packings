module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box02.Bounds

/-! # Gram checks for row 27516 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27516_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram20_right.bind (run row27516Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27516_2_gram54_run0 : Option (Grid 12) := box27516_2_gram54_run0Rows.map Grid.ofRows
private theorem box27516_2_gram54_run0_eq : (box27516_2_gram20_right.bind (run row27516Orientation.signs 1 0x96b1)) = box27516_2_gram54_run0 := by decide +kernel

private theorem box27516_2_gram54_run : box27516_2_gram20_right.bind (run row27516Orientation.signs 1 0x96b1) = box27516_2_gram54_run0 :=
  box27516_2_gram54_run0_eq

private def box27516_2_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram54_run0 0 0 5 9 (-59488447740189) false).map Grid.toRows)
private def box27516_2_gram54_left : Option (Grid 12) := box27516_2_gram54_leftRows.map Grid.ofRows
private theorem box27516_2_gram54_left_eq : splitChild? row27516Orientation.signs box27516_2_gram54_run0 0 0 5 9 (-59488447740189) false = box27516_2_gram54_left := by decide +kernel

private def box27516_2_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram54_run0 0 0 5 9 (-59488447740189) true).map Grid.toRows)
private def box27516_2_gram54_right : Option (Grid 12) := box27516_2_gram54_rightRows.map Grid.ofRows
private theorem box27516_2_gram54_right_eq : splitChild? row27516Orientation.signs box27516_2_gram54_run0 0 0 5 9 (-59488447740189) true = box27516_2_gram54_right := by decide +kernel

private def box27516_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram54_left.bind (run row27516Orientation.signs 1 0x65b9))).map Grid.toRows)
private def box27516_2_gram55_run0 : Option (Grid 12) := box27516_2_gram55_run0Rows.map Grid.ofRows
private theorem box27516_2_gram55_run0_eq : (box27516_2_gram54_left.bind (run row27516Orientation.signs 1 0x65b9)) = box27516_2_gram55_run0 := by decide +kernel

private theorem box27516_2_gram55_run : box27516_2_gram54_left.bind (run row27516Orientation.signs 1 0x65b9) = box27516_2_gram55_run0 :=
  box27516_2_gram55_run0_eq

private def box27516_2_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram55_run0 0 0 1 9 (153633401135546) false).map Grid.toRows)
private def box27516_2_gram55_left : Option (Grid 12) := box27516_2_gram55_leftRows.map Grid.ofRows
private theorem box27516_2_gram55_left_eq : splitChild? row27516Orientation.signs box27516_2_gram55_run0 0 0 1 9 (153633401135546) false = box27516_2_gram55_left := by decide +kernel

private def box27516_2_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram55_run0 0 0 1 9 (153633401135546) true).map Grid.toRows)
private def box27516_2_gram55_right : Option (Grid 12) := box27516_2_gram55_rightRows.map Grid.ofRows
private theorem box27516_2_gram55_right_eq : splitChild? row27516Orientation.signs box27516_2_gram55_run0 0 0 1 9 (153633401135546) true = box27516_2_gram55_right := by decide +kernel

private def box27516_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram55_left.bind (run row27516Orientation.signs 28 0x602121606021216082a76021879070622160974076406120609470624031602121607640639460944381803140318193b093804343919031))).map Grid.toRows)
private def box27516_2_gram56_run0 : Option (Grid 12) := box27516_2_gram56_run0Rows.map Grid.ofRows
private theorem box27516_2_gram56_run0_eq : (box27516_2_gram55_left.bind (run row27516Orientation.signs 28 0x602121606021216082a76021879070622160974076406120609470624031602121607640639460944381803140318193b093804343919031)) = box27516_2_gram56_run0 := by decide +kernel

private theorem box27516_2_gram56_run : box27516_2_gram55_left.bind (run row27516Orientation.signs 28 0x602121606021216082a76021879070622160974076406120609470624031602121607640639460944381803140318193b093804343919031) = box27516_2_gram56_run0 :=
  box27516_2_gram56_run0_eq

private def box27516_2_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram56_run0 0 0 5 9 (-81355906648340) false).map Grid.toRows)
private def box27516_2_gram56_left : Option (Grid 12) := box27516_2_gram56_leftRows.map Grid.ofRows
private theorem box27516_2_gram56_left_eq : splitChild? row27516Orientation.signs box27516_2_gram56_run0 0 0 5 9 (-81355906648340) false = box27516_2_gram56_left := by decide +kernel

private def box27516_2_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram56_run0 0 0 5 9 (-81355906648340) true).map Grid.toRows)
private def box27516_2_gram56_right : Option (Grid 12) := box27516_2_gram56_rightRows.map Grid.ofRows
private theorem box27516_2_gram56_right_eq : splitChild? row27516Orientation.signs box27516_2_gram56_run0 0 0 5 9 (-81355906648340) true = box27516_2_gram56_right := by decide +kernel

private def box27516_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram56_left.bind (run row27516Orientation.signs 25 0x216565b352b321b3b263635263b132b1b26152616351216065205310b21052103210b195b095b09465b3b453549150916310))).map Grid.toRows)
private def box27516_2_gram57_run0 : Option (Grid 12) := box27516_2_gram57_run0Rows.map Grid.ofRows
private theorem box27516_2_gram57_run0_eq : (box27516_2_gram56_left.bind (run row27516Orientation.signs 25 0x216565b352b321b3b263635263b132b1b26152616351216065205310b21052103210b195b095b09465b3b453549150916310)) = box27516_2_gram57_run0 := by decide +kernel

private theorem box27516_2_gram57_run : box27516_2_gram56_left.bind (run row27516Orientation.signs 25 0x216565b352b321b3b263635263b132b1b26152616351216065205310b21052103210b195b095b09465b3b453549150916310) = box27516_2_gram57_run0 :=
  box27516_2_gram57_run0_eq

def box27516_2_gram57 : Tree 12 := .close 25 0x216565b352b321b3b263635263b132b1b26152616351216065205310b21052103210b195b095b09465b3b453549150916310
private theorem box27516_2_gram57_checked : box27516_2_gram57.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram56_left = true :=
  Tree.checkToFrom_close_eq box27516_2_gram57_run (by decide +kernel)

private def box27516_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram56_right.bind (run row27516Orientation.signs 7 0x65b363103210b195859360212160))).map Grid.toRows)
private def box27516_2_gram58_run0 : Option (Grid 12) := box27516_2_gram58_run0Rows.map Grid.ofRows
private theorem box27516_2_gram58_run0_eq : (box27516_2_gram56_right.bind (run row27516Orientation.signs 7 0x65b363103210b195859360212160)) = box27516_2_gram58_run0 := by decide +kernel

private theorem box27516_2_gram58_run : box27516_2_gram56_right.bind (run row27516Orientation.signs 7 0x65b363103210b195859360212160) = box27516_2_gram58_run0 :=
  box27516_2_gram58_run0_eq

private def box27516_2_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram58_run0 0 0 1 9 (139597036547777) false).map Grid.toRows)
private def box27516_2_gram58_left : Option (Grid 12) := box27516_2_gram58_leftRows.map Grid.ofRows
private theorem box27516_2_gram58_left_eq : splitChild? row27516Orientation.signs box27516_2_gram58_run0 0 0 1 9 (139597036547777) false = box27516_2_gram58_left := by decide +kernel

private def box27516_2_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram58_run0 0 0 1 9 (139597036547777) true).map Grid.toRows)
private def box27516_2_gram58_right : Option (Grid 12) := box27516_2_gram58_rightRows.map Grid.ofRows
private theorem box27516_2_gram58_right_eq : splitChild? row27516Orientation.signs box27516_2_gram58_run0 0 0 1 9 (139597036547777) true = box27516_2_gram58_right := by decide +kernel

private def box27516_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram58_left.bind (run row27516Orientation.signs 32 0x92759265926465b352b34281b261526142619631923121809740823063206120321075a885a787a5609482b132b1b2618031403160218790759021809740923082306120521075a86094849381938093804343915091874190317190))).map Grid.toRows)
private def box27516_2_gram59_run0 : Option (Grid 12) := box27516_2_gram59_run0Rows.map Grid.ofRows
private theorem box27516_2_gram59_run0_eq : (box27516_2_gram58_left.bind (run row27516Orientation.signs 32 0x92759265926465b352b34281b261526142619631923121809740823063206120321075a885a787a5609482b132b1b2618031403160218790759021809740923082306120521075a86094849381938093804343915091874190317190)) = box27516_2_gram59_run0 := by decide +kernel

private def box27516_2_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram59_run0.bind (run row27516Orientation.signs 14 0x92759265926465b352b34281b2615261426196319231218097408230))).map Grid.toRows)
private def box27516_2_gram59_run32 : Option (Grid 12) := box27516_2_gram59_run32Rows.map Grid.ofRows
private theorem box27516_2_gram59_run32_eq : (box27516_2_gram59_run0.bind (run row27516Orientation.signs 14 0x92759265926465b352b34281b2615261426196319231218097408230)) = box27516_2_gram59_run32 := by decide +kernel

private theorem box27516_2_gram59_run : box27516_2_gram58_left.bind (run row27516Orientation.signs 46 0x92759265926465b352b34281b261526142619631923121809740823063206120321075a885a787a5609482b132b1b2618031403160218790759021809740923082306120521075a86094849381938093804343915091874190317190) = box27516_2_gram59_run32 :=
  run_from_eq row27516Orientation.signs 32 14 0x92759265926465b352b34281b261526142619631923121809740823063206120321075a885a787a5609482b132b1b2618031403160218790759021809740923082306120521075a86094849381938093804343915091874190317190 box27516_2_gram59_run0_eq (box27516_2_gram59_run32_eq)

def box27516_2_gram59 : Tree 12 := .close 46 0x92759265926465b352b34281b261526142619631923121809740823063206120321075a885a787a5609482b132b1b2618031403160218790759021809740923082306120521075a86094849381938093804343915091874190317190
private theorem box27516_2_gram59_checked : box27516_2_gram59.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram58_left = true :=
  Tree.checkToFrom_close_eq box27516_2_gram59_run (by decide +kernel)

private def box27516_2_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram58_right.bind (run row27516Orientation.signs 23 0xb362b352635263b132b1b2615261218082306120b2105210b098b195609481938093804396b1b891439150919031))).map Grid.toRows)
private def box27516_2_gram60_run0 : Option (Grid 12) := box27516_2_gram60_run0Rows.map Grid.ofRows
private theorem box27516_2_gram60_run0_eq : (box27516_2_gram58_right.bind (run row27516Orientation.signs 23 0xb362b352635263b132b1b2615261218082306120b2105210b098b195609481938093804396b1b891439150919031)) = box27516_2_gram60_run0 := by decide +kernel

private theorem box27516_2_gram60_run : box27516_2_gram58_right.bind (run row27516Orientation.signs 23 0xb362b352635263b132b1b2615261218082306120b2105210b098b195609481938093804396b1b891439150919031) = box27516_2_gram60_run0 :=
  box27516_2_gram60_run0_eq

def box27516_2_gram60 : Tree 12 := .close 23 0xb362b352635263b132b1b2615261218082306120b2105210b098b195609481938093804396b1b891439150919031
private theorem box27516_2_gram60_checked : box27516_2_gram60.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram58_right = true :=
  Tree.checkToFrom_close_eq box27516_2_gram60_run (by decide +kernel)

def box27516_2_gram58 : Tree 12 := .split 7 0x65b363103210b195859360212160 1 9 (139597036547777) box27516_2_gram59 box27516_2_gram60
private theorem box27516_2_gram58_checked : box27516_2_gram58.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram56_right = true :=
  Tree.checkToFrom_split_eq box27516_2_gram58_run box27516_2_gram58_left_eq box27516_2_gram58_right_eq box27516_2_gram59_checked box27516_2_gram60_checked

def box27516_2_gram56 : Tree 12 := .split 28 0x602121606021216082a76021879070622160974076406120609470624031602121607640639460944381803140318193b093804343919031 5 9 (-81355906648340) box27516_2_gram57 box27516_2_gram58
private theorem box27516_2_gram56_checked : box27516_2_gram56.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram55_left = true :=
  Tree.checkToFrom_split_eq box27516_2_gram56_run box27516_2_gram56_left_eq box27516_2_gram56_right_eq box27516_2_gram57_checked box27516_2_gram58_checked

private def box27516_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram55_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_2_gram61_run0 : Option (Grid 12) := box27516_2_gram61_run0Rows.map Grid.ofRows
private theorem box27516_2_gram61_run0_eq : (box27516_2_gram55_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_2_gram61_run0 := by decide +kernel

private theorem box27516_2_gram61_run : box27516_2_gram55_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_2_gram61_run0 :=
  box27516_2_gram61_run0_eq

def box27516_2_gram61 : Tree 12 := .close 1 0x9051
private theorem box27516_2_gram61_checked : box27516_2_gram61.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram55_right = true :=
  Tree.checkToFrom_close_eq box27516_2_gram61_run (by decide +kernel)

def box27516_2_gram55 : Tree 12 := .split 1 0x65b9 1 9 (153633401135546) box27516_2_gram56 box27516_2_gram61
private theorem box27516_2_gram55_checked : box27516_2_gram55.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram54_left = true :=
  Tree.checkToFrom_split_eq box27516_2_gram55_run box27516_2_gram55_left_eq box27516_2_gram55_right_eq box27516_2_gram56_checked box27516_2_gram61_checked

private def box27516_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram54_right.bind (run row27516Orientation.signs 2 0xb8958593))).map Grid.toRows)
private def box27516_2_gram62_run0 : Option (Grid 12) := box27516_2_gram62_run0Rows.map Grid.ofRows
private theorem box27516_2_gram62_run0_eq : (box27516_2_gram54_right.bind (run row27516Orientation.signs 2 0xb8958593)) = box27516_2_gram62_run0 := by decide +kernel

private theorem box27516_2_gram62_run : box27516_2_gram54_right.bind (run row27516Orientation.signs 2 0xb8958593) = box27516_2_gram62_run0 :=
  box27516_2_gram62_run0_eq

private def box27516_2_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram62_run0 0 0 1 9 (165228431409660) false).map Grid.toRows)
private def box27516_2_gram62_left : Option (Grid 12) := box27516_2_gram62_leftRows.map Grid.ofRows
private theorem box27516_2_gram62_left_eq : splitChild? row27516Orientation.signs box27516_2_gram62_run0 0 0 1 9 (165228431409660) false = box27516_2_gram62_left := by decide +kernel

private def box27516_2_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram62_run0 0 0 1 9 (165228431409660) true).map Grid.toRows)
private def box27516_2_gram62_right : Option (Grid 12) := box27516_2_gram62_rightRows.map Grid.ofRows
private theorem box27516_2_gram62_right_eq : splitChild? row27516Orientation.signs box27516_2_gram62_run0 0 0 1 9 (165228431409660) true = box27516_2_gram62_right := by decide +kernel

private def box27516_2_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram62_left.bind (run row27516Orientation.signs 13 0x8790706260212160764060944031438181938043439180919031))).map Grid.toRows)
private def box27516_2_gram63_run0 : Option (Grid 12) := box27516_2_gram63_run0Rows.map Grid.ofRows
private theorem box27516_2_gram63_run0_eq : (box27516_2_gram62_left.bind (run row27516Orientation.signs 13 0x8790706260212160764060944031438181938043439180919031)) = box27516_2_gram63_run0 := by decide +kernel

private theorem box27516_2_gram63_run : box27516_2_gram62_left.bind (run row27516Orientation.signs 13 0x8790706260212160764060944031438181938043439180919031) = box27516_2_gram63_run0 :=
  box27516_2_gram63_run0_eq

private def box27516_2_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram63_run0 0 0 5 9 (-37620988832038) false).map Grid.toRows)
private def box27516_2_gram63_left : Option (Grid 12) := box27516_2_gram63_leftRows.map Grid.ofRows
private theorem box27516_2_gram63_left_eq : splitChild? row27516Orientation.signs box27516_2_gram63_run0 0 0 5 9 (-37620988832038) false = box27516_2_gram63_left := by decide +kernel

private def box27516_2_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram63_run0 0 0 5 9 (-37620988832038) true).map Grid.toRows)
private def box27516_2_gram63_right : Option (Grid 12) := box27516_2_gram63_rightRows.map Grid.ofRows
private theorem box27516_2_gram63_right_eq : splitChild? row27516Orientation.signs box27516_2_gram63_run0 0 0 5 9 (-37620988832038) true = box27516_2_gram63_right := by decide +kernel

private def box27516_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram63_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_2_gram64_run0 : Option (Grid 12) := box27516_2_gram64_run0Rows.map Grid.ofRows
private theorem box27516_2_gram64_run0_eq : (box27516_2_gram63_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_2_gram64_run0 := by decide +kernel

private theorem box27516_2_gram64_run : box27516_2_gram63_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_2_gram64_run0 :=
  box27516_2_gram64_run0_eq

private def box27516_2_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram64_run0 0 0 1 9 (145394551684834) false).map Grid.toRows)
private def box27516_2_gram64_left : Option (Grid 12) := box27516_2_gram64_leftRows.map Grid.ofRows
private theorem box27516_2_gram64_left_eq : splitChild? row27516Orientation.signs box27516_2_gram64_run0 0 0 1 9 (145394551684834) false = box27516_2_gram64_left := by decide +kernel

private def box27516_2_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram64_run0 0 0 1 9 (145394551684834) true).map Grid.toRows)
private def box27516_2_gram64_right : Option (Grid 12) := box27516_2_gram64_rightRows.map Grid.ofRows
private theorem box27516_2_gram64_right_eq : splitChild? row27516Orientation.signs box27516_2_gram64_run0 0 0 1 9 (145394551684834) true = box27516_2_gram64_right := by decide +kernel

private def box27516_2_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram64_left.bind (run row27516Orientation.signs 23 0x87a587907590974075a885a787a57062879075909740764075a86094804370624031879076406094439180919031))).map Grid.toRows)
private def box27516_2_gram65_run0 : Option (Grid 12) := box27516_2_gram65_run0Rows.map Grid.ofRows
private theorem box27516_2_gram65_run0_eq : (box27516_2_gram64_left.bind (run row27516Orientation.signs 23 0x87a587907590974075a885a787a57062879075909740764075a86094804370624031879076406094439180919031)) = box27516_2_gram65_run0 := by decide +kernel

private theorem box27516_2_gram65_run : box27516_2_gram64_left.bind (run row27516Orientation.signs 23 0x87a587907590974075a885a787a57062879075909740764075a86094804370624031879076406094439180919031) = box27516_2_gram65_run0 :=
  box27516_2_gram65_run0_eq

def box27516_2_gram65 : Tree 12 := .close 23 0x87a587907590974075a885a787a57062879075909740764075a86094804370624031879076406094439180919031
private theorem box27516_2_gram65_checked : box27516_2_gram65.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram64_left = true :=
  Tree.checkToFrom_close_eq box27516_2_gram65_run (by decide +kernel)

private def box27516_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram64_right.bind (run row27516Orientation.signs 8 0x6120609440818031819396b184919031))).map Grid.toRows)
private def box27516_2_gram66_run0 : Option (Grid 12) := box27516_2_gram66_run0Rows.map Grid.ofRows
private theorem box27516_2_gram66_run0_eq : (box27516_2_gram64_right.bind (run row27516Orientation.signs 8 0x6120609440818031819396b184919031)) = box27516_2_gram66_run0 := by decide +kernel

private theorem box27516_2_gram66_run : box27516_2_gram64_right.bind (run row27516Orientation.signs 8 0x6120609440818031819396b184919031) = box27516_2_gram66_run0 :=
  box27516_2_gram66_run0_eq

def box27516_2_gram66 : Tree 12 := .close 8 0x6120609440818031819396b184919031
private theorem box27516_2_gram66_checked : box27516_2_gram66.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram64_right = true :=
  Tree.checkToFrom_close_eq box27516_2_gram66_run (by decide +kernel)

def box27516_2_gram64 : Tree 12 := .split 1 0x8593 1 9 (145394551684834) box27516_2_gram65 box27516_2_gram66
private theorem box27516_2_gram64_checked : box27516_2_gram64.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram63_left = true :=
  Tree.checkToFrom_split_eq box27516_2_gram64_run box27516_2_gram64_left_eq box27516_2_gram64_right_eq box27516_2_gram65_checked box27516_2_gram66_checked

private def box27516_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram63_right.bind (run row27516Orientation.signs 18 0x93a8a395a983a970a398a095a983a0835031a3985097a395a985859385b953b975a88593))).map Grid.toRows)
private def box27516_2_gram67_run0 : Option (Grid 12) := box27516_2_gram67_run0Rows.map Grid.ofRows
private theorem box27516_2_gram67_run0_eq : (box27516_2_gram63_right.bind (run row27516Orientation.signs 18 0x93a8a395a983a970a398a095a983a0835031a3985097a395a985859385b953b975a88593)) = box27516_2_gram67_run0 := by decide +kernel

private theorem box27516_2_gram67_run : box27516_2_gram63_right.bind (run row27516Orientation.signs 18 0x93a8a395a983a970a398a095a983a0835031a3985097a395a985859385b953b975a88593) = box27516_2_gram67_run0 :=
  box27516_2_gram67_run0_eq

def box27516_2_gram67 : Tree 12 := .close 18 0x93a8a395a983a970a398a095a983a0835031a3985097a395a985859385b953b975a88593
private theorem box27516_2_gram67_checked : box27516_2_gram67.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram63_right = true :=
  Tree.checkToFrom_close_eq box27516_2_gram67_run (by decide +kernel)

def box27516_2_gram63 : Tree 12 := .split 13 0x8790706260212160764060944031438181938043439180919031 5 9 (-37620988832038) box27516_2_gram64 box27516_2_gram67
private theorem box27516_2_gram63_checked : box27516_2_gram63.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram62_left = true :=
  Tree.checkToFrom_split_eq box27516_2_gram63_run box27516_2_gram63_left_eq box27516_2_gram63_right_eq box27516_2_gram64_checked box27516_2_gram67_checked

private def box27516_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram62_right.bind (run row27516Orientation.signs 31 0xb0626081b061602121808270874082306120b210321086b960947062b89160814081b031803184902160764086b96094b1938193804396b14391b0919031))).map Grid.toRows)
private def box27516_2_gram68_run0 : Option (Grid 12) := box27516_2_gram68_run0Rows.map Grid.ofRows
private theorem box27516_2_gram68_run0_eq : (box27516_2_gram62_right.bind (run row27516Orientation.signs 31 0xb0626081b061602121808270874082306120b210321086b960947062b89160814081b031803184902160764086b96094b1938193804396b14391b0919031)) = box27516_2_gram68_run0 := by decide +kernel

private theorem box27516_2_gram68_run : box27516_2_gram62_right.bind (run row27516Orientation.signs 31 0xb0626081b061602121808270874082306120b210321086b960947062b89160814081b031803184902160764086b96094b1938193804396b14391b0919031) = box27516_2_gram68_run0 :=
  box27516_2_gram68_run0_eq

def box27516_2_gram68 : Tree 12 := .close 31 0xb0626081b061602121808270874082306120b210321086b960947062b89160814081b031803184902160764086b96094b1938193804396b14391b0919031
private theorem box27516_2_gram68_checked : box27516_2_gram68.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram62_right = true :=
  Tree.checkToFrom_close_eq box27516_2_gram68_run (by decide +kernel)

def box27516_2_gram62 : Tree 12 := .split 2 0xb8958593 1 9 (165228431409660) box27516_2_gram63 box27516_2_gram68
private theorem box27516_2_gram62_checked : box27516_2_gram62.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram54_right = true :=
  Tree.checkToFrom_split_eq box27516_2_gram62_run box27516_2_gram62_left_eq box27516_2_gram62_right_eq box27516_2_gram63_checked box27516_2_gram68_checked

def box27516_2_gram54 : Tree 12 := .split 1 0x96b1 5 9 (-59488447740189) box27516_2_gram55 box27516_2_gram62
theorem box27516_2_gram54_checked : box27516_2_gram54.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box27516_2_gram54_run box27516_2_gram54_left_eq box27516_2_gram54_right_eq box27516_2_gram55_checked box27516_2_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
