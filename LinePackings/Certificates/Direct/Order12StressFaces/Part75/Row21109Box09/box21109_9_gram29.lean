module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box09.Bounds

/-! # Gram checks for row 21109 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21109_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram28_left.bind (run row21109Orientation.signs 32 0xa054a49090b7b1a5a054b283b0838032a49090b7b3877385a054b083b5738253803253718271a490b7a890b7b3877385a054b083a73281327132803253718271a49090b7b387a054b083a490b7a890b7b3877385b083a2538253a73281327132803253718271a051b7a8b3877385a2538253a732a1328132713253718271b7a87385a2538253a732813253718271713273859054a793a2538253a732762173217120))).map Grid.toRows)
private def box21109_9_gram29_run0 : Option (Grid 12) := box21109_9_gram29_run0Rows.map Grid.ofRows
private theorem box21109_9_gram29_run0_eq : (box21109_9_gram28_left.bind (run row21109Orientation.signs 32 0xa054a49090b7b1a5a054b283b0838032a49090b7b3877385a054b083b5738253803253718271a490b7a890b7b3877385a054b083a73281327132803253718271a49090b7b387a054b083a490b7a890b7b3877385b083a2538253a73281327132803253718271a051b7a8b3877385a2538253a732a1328132713253718271b7a87385a2538253a732813253718271713273859054a793a2538253a732762173217120)) = box21109_9_gram29_run0 := by decide +kernel

private def box21109_9_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram29_run0.bind (run row21109Orientation.signs 32 0xa054a49090b7b1a5a054b283b0838032a49090b7b3877385a054b083b5738253803253718271a490b7a890b7b3877385a054b083a73281327132803253718271a49090b7b387a054b083a490b7a890b7b3877385b083a2538253a732813271328032))).map Grid.toRows)
private def box21109_9_gram29_run32 : Option (Grid 12) := box21109_9_gram29_run32Rows.map Grid.ofRows
private theorem box21109_9_gram29_run32_eq : (box21109_9_gram29_run0.bind (run row21109Orientation.signs 32 0xa054a49090b7b1a5a054b283b0838032a49090b7b3877385a054b083b5738253803253718271a490b7a890b7b3877385a054b083a73281327132803253718271a49090b7b387a054b083a490b7a890b7b3877385b083a2538253a732813271328032)) = box21109_9_gram29_run32 := by decide +kernel

private def box21109_9_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram29_run32.bind (run row21109Orientation.signs 17 0xa054a49090b7b1a5a054b283b0838032a49090b7b3877385a054b083b57382538032))).map Grid.toRows)
private def box21109_9_gram29_run64 : Option (Grid 12) := box21109_9_gram29_run64Rows.map Grid.ofRows
private theorem box21109_9_gram29_run64_eq : (box21109_9_gram29_run32.bind (run row21109Orientation.signs 17 0xa054a49090b7b1a5a054b283b0838032a49090b7b3877385a054b083b57382538032)) = box21109_9_gram29_run64 := by decide +kernel

private theorem box21109_9_gram29_run : box21109_9_gram28_left.bind (run row21109Orientation.signs 81 0xa054a49090b7b1a5a054b283b0838032a49090b7b3877385a054b083b5738253803253718271a490b7a890b7b3877385a054b083a73281327132803253718271a49090b7b387a054b083a490b7a890b7b3877385b083a2538253a73281327132803253718271a051b7a8b3877385a2538253a732a1328132713253718271b7a87385a2538253a732813253718271713273859054a793a2538253a732762173217120) = box21109_9_gram29_run64 :=
  run_from_eq row21109Orientation.signs 32 49 0xa054a49090b7b1a5a054b283b0838032a49090b7b3877385a054b083b5738253803253718271a490b7a890b7b3877385a054b083a73281327132803253718271a49090b7b387a054b083a490b7a890b7b3877385b083a2538253a73281327132803253718271a051b7a8b3877385a2538253a732a1328132713253718271b7a87385a2538253a732813253718271713273859054a793a2538253a732762173217120 box21109_9_gram29_run0_eq (run_from_eq row21109Orientation.signs 32 17 0xa054a49090b7b1a5a054b283b0838032a49090b7b3877385a054b083b5738253803253718271a490b7a890b7b3877385a054b083a73281327132803253718271a49090b7b387a054b083a490b7a890b7b3877385b083a2538253a732813271328032 box21109_9_gram29_run32_eq (box21109_9_gram29_run64_eq))

private def box21109_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram29_run64 0 0 0 7 (159430516701293) false).map Grid.toRows)
private def box21109_9_gram29_left : Option (Grid 12) := box21109_9_gram29_leftRows.map Grid.ofRows
private theorem box21109_9_gram29_left_eq : splitChild? row21109Orientation.signs box21109_9_gram29_run64 0 0 0 7 (159430516701293) false = box21109_9_gram29_left := by decide +kernel

private def box21109_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram29_run64 0 0 0 7 (159430516701293) true).map Grid.toRows)
private def box21109_9_gram29_right : Option (Grid 12) := box21109_9_gram29_rightRows.map Grid.ofRows
private theorem box21109_9_gram29_right_eq : splitChild? row21109Orientation.signs box21109_9_gram29_run64 0 0 0 7 (159430516701293) true = box21109_9_gram29_right := by decide +kernel

private def box21109_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram29_left.bind (run row21109Orientation.signs 32 0xb8a48453857153715431b490a490b46073a890b7b096a054b073a0735073a382753281327132537182715431a4909640b7a873a890b7b397b0877385a054a793a783b073a073a2538253a38260727532813280325371827176217321a4907120))).map Grid.toRows)
private def box21109_9_gram30_run0 : Option (Grid 12) := box21109_9_gram30_run0Rows.map Grid.ofRows
private theorem box21109_9_gram30_run0_eq : (box21109_9_gram29_left.bind (run row21109Orientation.signs 32 0xb8a48453857153715431b490a490b46073a890b7b096a054b073a0735073a382753281327132537182715431a4909640b7a873a890b7b397b0877385a054a793a783b073a073a2538253a38260727532813280325371827176217321a4907120)) = box21109_9_gram30_run0 := by decide +kernel

private def box21109_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram30_run0.bind (run row21109Orientation.signs 16 0xb8a48453857153715431b490a490b46073a890b7b096a054b073a0735073a382))).map Grid.toRows)
private def box21109_9_gram30_run32 : Option (Grid 12) := box21109_9_gram30_run32Rows.map Grid.ofRows
private theorem box21109_9_gram30_run32_eq : (box21109_9_gram30_run0.bind (run row21109Orientation.signs 16 0xb8a48453857153715431b490a490b46073a890b7b096a054b073a0735073a382)) = box21109_9_gram30_run32 := by decide +kernel

private theorem box21109_9_gram30_run : box21109_9_gram29_left.bind (run row21109Orientation.signs 48 0xb8a48453857153715431b490a490b46073a890b7b096a054b073a0735073a382753281327132537182715431a4909640b7a873a890b7b397b0877385a054a793a783b073a073a2538253a38260727532813280325371827176217321a4907120) = box21109_9_gram30_run32 :=
  run_from_eq row21109Orientation.signs 32 16 0xb8a48453857153715431b490a490b46073a890b7b096a054b073a0735073a382753281327132537182715431a4909640b7a873a890b7b397b0877385a054a793a783b073a073a2538253a38260727532813280325371827176217321a4907120 box21109_9_gram30_run0_eq (box21109_9_gram30_run32_eq)

def box21109_9_gram30 : Tree 12 := .close 48 0xb8a48453857153715431b490a490b46073a890b7b096a054b073a0735073a382753281327132537182715431a4909640b7a873a890b7b397b0877385a054a793a783b073a073a2538253a38260727532813280325371827176217321a4907120
private theorem box21109_9_gram30_checked : box21109_9_gram30.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box21109_9_gram30_run (by decide +kernel)

private def box21109_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram29_right.bind (run row21109Orientation.signs 2 0x61406072))).map Grid.toRows)
private def box21109_9_gram31_run0 : Option (Grid 12) := box21109_9_gram31_run0Rows.map Grid.ofRows
private theorem box21109_9_gram31_run0_eq : (box21109_9_gram29_right.bind (run row21109Orientation.signs 2 0x61406072)) = box21109_9_gram31_run0 := by decide +kernel

private theorem box21109_9_gram31_run : box21109_9_gram29_right.bind (run row21109Orientation.signs 2 0x61406072) = box21109_9_gram31_run0 :=
  box21109_9_gram31_run0_eq

private def box21109_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram31_run0 0 0 1 2 (95883614723399) false).map Grid.toRows)
private def box21109_9_gram31_left : Option (Grid 12) := box21109_9_gram31_leftRows.map Grid.ofRows
private theorem box21109_9_gram31_left_eq : splitChild? row21109Orientation.signs box21109_9_gram31_run0 0 0 1 2 (95883614723399) false = box21109_9_gram31_left := by decide +kernel

private def box21109_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram31_run0 0 0 1 2 (95883614723399) true).map Grid.toRows)
private def box21109_9_gram31_right : Option (Grid 12) := box21109_9_gram31_rightRows.map Grid.ofRows
private theorem box21109_9_gram31_right_eq : splitChild? row21109Orientation.signs box21109_9_gram31_run0 0 0 1 2 (95883614723399) true = box21109_9_gram31_right := by decide +kernel

private def box21109_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram31_left.bind (run row21109Orientation.signs 32 0xa8b6a6909640864086baa6b890b7b096a054b083b073605284328032867182716521a690a4909640864061405410b7a890b7b3977385a054a793b08384538253b3a260526542a7327532a4328032423176216521732153215021712042103210))).map Grid.toRows)
private def box21109_9_gram32_run0 : Option (Grid 12) := box21109_9_gram32_run0Rows.map Grid.ofRows
private theorem box21109_9_gram32_run0_eq : (box21109_9_gram31_left.bind (run row21109Orientation.signs 32 0xa8b6a6909640864086baa6b890b7b096a054b083b073605284328032867182716521a690a4909640864061405410b7a890b7b3977385a054a793b08384538253b3a260526542a7327532a4328032423176216521732153215021712042103210)) = box21109_9_gram32_run0 := by decide +kernel

private def box21109_9_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram32_run0.bind (run row21109Orientation.signs 16 0xa8b6a6909640864086baa6b890b7b096a054b083b07360528432803286718271))).map Grid.toRows)
private def box21109_9_gram32_run32 : Option (Grid 12) := box21109_9_gram32_run32Rows.map Grid.ofRows
private theorem box21109_9_gram32_run32_eq : (box21109_9_gram32_run0.bind (run row21109Orientation.signs 16 0xa8b6a6909640864086baa6b890b7b096a054b083b07360528432803286718271)) = box21109_9_gram32_run32 := by decide +kernel

private theorem box21109_9_gram32_run : box21109_9_gram31_left.bind (run row21109Orientation.signs 48 0xa8b6a6909640864086baa6b890b7b096a054b083b073605284328032867182716521a690a4909640864061405410b7a890b7b3977385a054a793b08384538253b3a260526542a7327532a4328032423176216521732153215021712042103210) = box21109_9_gram32_run32 :=
  run_from_eq row21109Orientation.signs 32 16 0xa8b6a6909640864086baa6b890b7b096a054b083b073605284328032867182716521a690a4909640864061405410b7a890b7b3977385a054a793b08384538253b3a260526542a7327532a4328032423176216521732153215021712042103210 box21109_9_gram32_run0_eq (box21109_9_gram32_run32_eq)

def box21109_9_gram32 : Tree 12 := .close 48 0xa8b6a6909640864086baa6b890b7b096a054b083b073605284328032867182716521a690a4909640864061405410b7a890b7b3977385a054a793b08384538253b3a260526542a7327532a4328032423176216521732153215021712042103210
private theorem box21109_9_gram32_checked : box21109_9_gram32.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box21109_9_gram32_run (by decide +kernel)

private def box21109_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram31_right.bind (run row21109Orientation.signs 32 0xa8b686b1a69096408640614090b7b1a7a187b075a054905495a3a793a783b083b173b0738073b3a2a382605265427532a4328432813271328271a0515431823142316521732153215021213071203210))).map Grid.toRows)
private def box21109_9_gram33_run0 : Option (Grid 12) := box21109_9_gram33_run0Rows.map Grid.ofRows
private theorem box21109_9_gram33_run0_eq : (box21109_9_gram31_right.bind (run row21109Orientation.signs 32 0xa8b686b1a69096408640614090b7b1a7a187b075a054905495a3a793a783b083b173b0738073b3a2a382605265427532a4328432813271328271a0515431823142316521732153215021213071203210)) = box21109_9_gram33_run0 := by decide +kernel

private def box21109_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram33_run0.bind (run row21109Orientation.signs 8 0xa8b686b1a69096408640614090b7b1a7))).map Grid.toRows)
private def box21109_9_gram33_run32 : Option (Grid 12) := box21109_9_gram33_run32Rows.map Grid.ofRows
private theorem box21109_9_gram33_run32_eq : (box21109_9_gram33_run0.bind (run row21109Orientation.signs 8 0xa8b686b1a69096408640614090b7b1a7)) = box21109_9_gram33_run32 := by decide +kernel

private theorem box21109_9_gram33_run : box21109_9_gram31_right.bind (run row21109Orientation.signs 40 0xa8b686b1a69096408640614090b7b1a7a187b075a054905495a3a793a783b083b173b0738073b3a2a382605265427532a4328432813271328271a0515431823142316521732153215021213071203210) = box21109_9_gram33_run32 :=
  run_from_eq row21109Orientation.signs 32 8 0xa8b686b1a69096408640614090b7b1a7a187b075a054905495a3a793a783b083b173b0738073b3a2a382605265427532a4328432813271328271a0515431823142316521732153215021213071203210 box21109_9_gram33_run0_eq (box21109_9_gram33_run32_eq)

def box21109_9_gram33 : Tree 12 := .close 40 0xa8b686b1a69096408640614090b7b1a7a187b075a054905495a3a793a783b083b173b0738073b3a2a382605265427532a4328432813271328271a0515431823142316521732153215021213071203210
private theorem box21109_9_gram33_checked : box21109_9_gram33.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box21109_9_gram33_run (by decide +kernel)

def box21109_9_gram31 : Tree 12 := .split 2 0x61406072 1 2 (95883614723399) box21109_9_gram32 box21109_9_gram33
private theorem box21109_9_gram31_checked : box21109_9_gram31.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box21109_9_gram31_run box21109_9_gram31_left_eq box21109_9_gram31_right_eq box21109_9_gram32_checked box21109_9_gram33_checked

def box21109_9_gram29 : Tree 12 := .split 81 0xa054a49090b7b1a5a054b283b0838032a49090b7b3877385a054b083b5738253803253718271a490b7a890b7b3877385a054b083a73281327132803253718271a49090b7b387a054b083a490b7a890b7b3877385b083a2538253a73281327132803253718271a051b7a8b3877385a2538253a732a1328132713253718271b7a87385a2538253a732813253718271713273859054a793a2538253a732762173217120 0 7 (159430516701293) box21109_9_gram30 box21109_9_gram31
theorem box21109_9_gram29_checked : box21109_9_gram29.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram28_left = true :=
  Tree.checkToFrom_split_eq box21109_9_gram29_run box21109_9_gram29_left_eq box21109_9_gram29_right_eq box21109_9_gram30_checked box21109_9_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
