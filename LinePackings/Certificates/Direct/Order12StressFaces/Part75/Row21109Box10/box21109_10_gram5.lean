module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box10.Bounds

/-! # Gram checks for row 21109 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21109_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram4_left.bind (run row21109Orientation.signs 11 0x5410738553215021a253215353213210215353213210))).map Grid.toRows)
private def box21109_10_gram5_run0 : Option (Grid 12) := box21109_10_gram5_run0Rows.map Grid.ofRows
private theorem box21109_10_gram5_run0_eq : (box21109_10_gram4_left.bind (run row21109Orientation.signs 11 0x5410738553215021a253215353213210215353213210)) = box21109_10_gram5_run0 := by decide +kernel

private theorem box21109_10_gram5_run : box21109_10_gram4_left.bind (run row21109Orientation.signs 11 0x5410738553215021a253215353213210215353213210) = box21109_10_gram5_run0 :=
  box21109_10_gram5_run0_eq

private def box21109_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram5_run0 0 0 0 7 (175965778950451) false).map Grid.toRows)
private def box21109_10_gram5_left : Option (Grid 12) := box21109_10_gram5_leftRows.map Grid.ofRows
private theorem box21109_10_gram5_left_eq : splitChild? row21109Orientation.signs box21109_10_gram5_run0 0 0 0 7 (175965778950451) false = box21109_10_gram5_left := by decide +kernel

private def box21109_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram5_run0 0 0 0 7 (175965778950451) true).map Grid.toRows)
private def box21109_10_gram5_right : Option (Grid 12) := box21109_10_gram5_rightRows.map Grid.ofRows
private theorem box21109_10_gram5_right_eq : splitChild? row21109Orientation.signs box21109_10_gram5_run0 0 0 0 7 (175965778950451) true = box21109_10_gram5_right := by decide +kernel

private def box21109_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram5_left.bind (run row21109Orientation.signs 5 0x65436340605265436340))).map Grid.toRows)
private def box21109_10_gram6_run0 : Option (Grid 12) := box21109_10_gram6_run0Rows.map Grid.ofRows
private theorem box21109_10_gram6_run0_eq : (box21109_10_gram5_left.bind (run row21109Orientation.signs 5 0x65436340605265436340)) = box21109_10_gram6_run0 := by decide +kernel

private theorem box21109_10_gram6_run : box21109_10_gram5_left.bind (run row21109Orientation.signs 5 0x65436340605265436340) = box21109_10_gram6_run0 :=
  box21109_10_gram6_run0_eq

private def box21109_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram6_run0 0 0 0 7 (159468675507890) false).map Grid.toRows)
private def box21109_10_gram6_left : Option (Grid 12) := box21109_10_gram6_leftRows.map Grid.ofRows
private theorem box21109_10_gram6_left_eq : splitChild? row21109Orientation.signs box21109_10_gram6_run0 0 0 0 7 (159468675507890) false = box21109_10_gram6_left := by decide +kernel

private def box21109_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram6_run0 0 0 0 7 (159468675507890) true).map Grid.toRows)
private def box21109_10_gram6_right : Option (Grid 12) := box21109_10_gram6_rightRows.map Grid.ofRows
private theorem box21109_10_gram6_right_eq : splitChild? row21109Orientation.signs box21109_10_gram6_run0 0 0 0 7 (159468675507890) true = box21109_10_gram6_right := by decide +kernel

private def box21109_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram6_left.bind (run row21109Orientation.signs 20 0x614090b76052b083654363406052b37565439041634091b7b187b087b175b5736052735175207120))).map Grid.toRows)
private def box21109_10_gram7_run0 : Option (Grid 12) := box21109_10_gram7_run0Rows.map Grid.ofRows
private theorem box21109_10_gram7_run0_eq : (box21109_10_gram6_left.bind (run row21109Orientation.signs 20 0x614090b76052b083654363406052b37565439041634091b7b187b087b175b5736052735175207120)) = box21109_10_gram7_run0 := by decide +kernel

private theorem box21109_10_gram7_run : box21109_10_gram6_left.bind (run row21109Orientation.signs 20 0x614090b76052b083654363406052b37565439041634091b7b187b087b175b5736052735175207120) = box21109_10_gram7_run0 :=
  box21109_10_gram7_run0_eq

private def box21109_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram7_run0 0 0 1 2 (71632725077208) false).map Grid.toRows)
private def box21109_10_gram7_left : Option (Grid 12) := box21109_10_gram7_leftRows.map Grid.ofRows
private theorem box21109_10_gram7_left_eq : splitChild? row21109Orientation.signs box21109_10_gram7_run0 0 0 1 2 (71632725077208) false = box21109_10_gram7_left := by decide +kernel

private def box21109_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram7_run0 0 0 1 2 (71632725077208) true).map Grid.toRows)
private def box21109_10_gram7_right : Option (Grid 12) := box21109_10_gram7_rightRows.map Grid.ofRows
private theorem box21109_10_gram7_right_eq : splitChild? row21109Orientation.signs box21109_10_gram7_run0 0 0 1 2 (71632725077208) true = box21109_10_gram7_right := by decide +kernel

private def box21109_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram7_left.bind (run row21109Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21109_10_gram8_run0 : Option (Grid 12) := box21109_10_gram8_run0Rows.map Grid.ofRows
private theorem box21109_10_gram8_run0_eq : (box21109_10_gram7_left.bind (run row21109Orientation.signs 2 0x10323251)) = box21109_10_gram8_run0 := by decide +kernel

private theorem box21109_10_gram8_run : box21109_10_gram7_left.bind (run row21109Orientation.signs 2 0x10323251) = box21109_10_gram8_run0 :=
  box21109_10_gram8_run0_eq

def box21109_10_gram8 : Tree 12 := .close 2 0x10323251
private theorem box21109_10_gram8_checked : box21109_10_gram8.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box21109_10_gram8_run (by decide +kernel)

private def box21109_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram7_right.bind (run row21109Orientation.signs 32 0xa8b6a6909640864086baa6b890b7b096a054b0738453807260528571827186216521a690a4909640614086baa6b8b7a890b7b38773858175a054b083654380726052a7327532813271328032867186216521a690a4909640634061405410b7a8b39773858175a054a7939073a253825365436052a7327532a43271328271543176216521732153215021712042103210))).map Grid.toRows)
private def box21109_10_gram9_run0 : Option (Grid 12) := box21109_10_gram9_run0Rows.map Grid.ofRows
private theorem box21109_10_gram9_run0_eq : (box21109_10_gram7_right.bind (run row21109Orientation.signs 32 0xa8b6a6909640864086baa6b890b7b096a054b0738453807260528571827186216521a690a4909640614086baa6b8b7a890b7b38773858175a054b083654380726052a7327532813271328032867186216521a690a4909640634061405410b7a8b39773858175a054a7939073a253825365436052a7327532a43271328271543176216521732153215021712042103210)) = box21109_10_gram9_run0 := by decide +kernel

private def box21109_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram9_run0.bind (run row21109Orientation.signs 32 0xa8b6a6909640864086baa6b890b7b096a054b0738453807260528571827186216521a690a4909640614086baa6b8b7a890b7b38773858175a054b083654380726052a732753281327132803286718621))).map Grid.toRows)
private def box21109_10_gram9_run32 : Option (Grid 12) := box21109_10_gram9_run32Rows.map Grid.ofRows
private theorem box21109_10_gram9_run32_eq : (box21109_10_gram9_run0.bind (run row21109Orientation.signs 32 0xa8b6a6909640864086baa6b890b7b096a054b0738453807260528571827186216521a690a4909640614086baa6b8b7a890b7b38773858175a054b083654380726052a732753281327132803286718621)) = box21109_10_gram9_run32 := by decide +kernel

private def box21109_10_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram9_run32.bind (run row21109Orientation.signs 8 0xa8b6a6909640864086baa6b890b7b096))).map Grid.toRows)
private def box21109_10_gram9_run64 : Option (Grid 12) := box21109_10_gram9_run64Rows.map Grid.ofRows
private theorem box21109_10_gram9_run64_eq : (box21109_10_gram9_run32.bind (run row21109Orientation.signs 8 0xa8b6a6909640864086baa6b890b7b096)) = box21109_10_gram9_run64 := by decide +kernel

private theorem box21109_10_gram9_run : box21109_10_gram7_right.bind (run row21109Orientation.signs 72 0xa8b6a6909640864086baa6b890b7b096a054b0738453807260528571827186216521a690a4909640614086baa6b8b7a890b7b38773858175a054b083654380726052a7327532813271328032867186216521a690a4909640634061405410b7a8b39773858175a054a7939073a253825365436052a7327532a43271328271543176216521732153215021712042103210) = box21109_10_gram9_run64 :=
  run_from_eq row21109Orientation.signs 32 40 0xa8b6a6909640864086baa6b890b7b096a054b0738453807260528571827186216521a690a4909640614086baa6b8b7a890b7b38773858175a054b083654380726052a7327532813271328032867186216521a690a4909640634061405410b7a8b39773858175a054a7939073a253825365436052a7327532a43271328271543176216521732153215021712042103210 box21109_10_gram9_run0_eq (run_from_eq row21109Orientation.signs 32 8 0xa8b6a6909640864086baa6b890b7b096a054b0738453807260528571827186216521a690a4909640614086baa6b8b7a890b7b38773858175a054b083654380726052a732753281327132803286718621 box21109_10_gram9_run32_eq (box21109_10_gram9_run64_eq))

def box21109_10_gram9 : Tree 12 := .close 72 0xa8b6a6909640864086baa6b890b7b096a054b0738453807260528571827186216521a690a4909640614086baa6b8b7a890b7b38773858175a054b083654380726052a7327532813271328032867186216521a690a4909640634061405410b7a8b39773858175a054a7939073a253825365436052a7327532a43271328271543176216521732153215021712042103210
private theorem box21109_10_gram9_checked : box21109_10_gram9.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box21109_10_gram9_run (by decide +kernel)

def box21109_10_gram7 : Tree 12 := .split 20 0x614090b76052b083654363406052b37565439041634091b7b187b087b175b5736052735175207120 1 2 (71632725077208) box21109_10_gram8 box21109_10_gram9
private theorem box21109_10_gram7_checked : box21109_10_gram7.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box21109_10_gram7_run box21109_10_gram7_left_eq box21109_10_gram7_right_eq box21109_10_gram8_checked box21109_10_gram9_checked

private theorem box21109_10_gram10_run : box21109_10_gram6_right.bind (run row21109Orientation.signs 0 0x0) = box21109_10_gram6_right :=
  run_from_zero row21109Orientation.signs 0 box21109_10_gram6_right

private def box21109_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram6_right 0 0 1 2 (71632725077208) false).map Grid.toRows)
private def box21109_10_gram10_left : Option (Grid 12) := box21109_10_gram10_leftRows.map Grid.ofRows
private theorem box21109_10_gram10_left_eq : splitChild? row21109Orientation.signs box21109_10_gram6_right 0 0 1 2 (71632725077208) false = box21109_10_gram10_left := by decide +kernel

private def box21109_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram6_right 0 0 1 2 (71632725077208) true).map Grid.toRows)
private def box21109_10_gram10_right : Option (Grid 12) := box21109_10_gram10_rightRows.map Grid.ofRows
private theorem box21109_10_gram10_right_eq : splitChild? row21109Orientation.signs box21109_10_gram6_right 0 0 1 2 (71632725077208) true = box21109_10_gram10_right := by decide +kernel

private def box21109_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram10_left.bind (run row21109Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21109_10_gram11_run0 : Option (Grid 12) := box21109_10_gram11_run0Rows.map Grid.ofRows
private theorem box21109_10_gram11_run0_eq : (box21109_10_gram10_left.bind (run row21109Orientation.signs 2 0x10323251)) = box21109_10_gram11_run0 := by decide +kernel

private theorem box21109_10_gram11_run : box21109_10_gram10_left.bind (run row21109Orientation.signs 2 0x10323251) = box21109_10_gram11_run0 :=
  box21109_10_gram11_run0_eq

def box21109_10_gram11 : Tree 12 := .close 2 0x10323251
private theorem box21109_10_gram11_checked : box21109_10_gram11.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box21109_10_gram11_run (by decide +kernel)

private def box21109_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram10_right.bind (run row21109Orientation.signs 9 0x7385b3758253a432a1325321732042103210))).map Grid.toRows)
private def box21109_10_gram12_run0 : Option (Grid 12) := box21109_10_gram12_run0Rows.map Grid.ofRows
private theorem box21109_10_gram12_run0_eq : (box21109_10_gram10_right.bind (run row21109Orientation.signs 9 0x7385b3758253a432a1325321732042103210)) = box21109_10_gram12_run0 := by decide +kernel

private theorem box21109_10_gram12_run : box21109_10_gram10_right.bind (run row21109Orientation.signs 9 0x7385b3758253a432a1325321732042103210) = box21109_10_gram12_run0 :=
  box21109_10_gram12_run0_eq

private def box21109_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram12_run0 0 0 0 7 (167717227229170) false).map Grid.toRows)
private def box21109_10_gram12_left : Option (Grid 12) := box21109_10_gram12_leftRows.map Grid.ofRows
private theorem box21109_10_gram12_left_eq : splitChild? row21109Orientation.signs box21109_10_gram12_run0 0 0 0 7 (167717227229170) false = box21109_10_gram12_left := by decide +kernel

private def box21109_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram12_run0 0 0 0 7 (167717227229170) true).map Grid.toRows)
private def box21109_10_gram12_right : Option (Grid 12) := box21109_10_gram12_rightRows.map Grid.ofRows
private theorem box21109_10_gram12_right_eq : splitChild? row21109Orientation.signs box21109_10_gram12_run0 0 0 0 7 (167717227229170) true = box21109_10_gram12_right := by decide +kernel

private def box21109_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram12_left.bind (run row21109Orientation.signs 32 0x9076a05496409076964090769640907696409076605276216521964061406052654365216340614090b7b087b175b283b083b57374536052803282716521614075207120))).map Grid.toRows)
private def box21109_10_gram13_run0 : Option (Grid 12) := box21109_10_gram13_run0Rows.map Grid.ofRows
private theorem box21109_10_gram13_run0_eq : (box21109_10_gram12_left.bind (run row21109Orientation.signs 32 0x9076a05496409076964090769640907696409076605276216521964061406052654365216340614090b7b087b175b283b083b57374536052803282716521614075207120)) = box21109_10_gram13_run0 := by decide +kernel

private def box21109_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram13_run0.bind (run row21109Orientation.signs 2 0x9076a054))).map Grid.toRows)
private def box21109_10_gram13_run32 : Option (Grid 12) := box21109_10_gram13_run32Rows.map Grid.ofRows
private theorem box21109_10_gram13_run32_eq : (box21109_10_gram13_run0.bind (run row21109Orientation.signs 2 0x9076a054)) = box21109_10_gram13_run32 := by decide +kernel

private theorem box21109_10_gram13_run : box21109_10_gram12_left.bind (run row21109Orientation.signs 34 0x9076a05496409076964090769640907696409076605276216521964061406052654365216340614090b7b087b175b283b083b57374536052803282716521614075207120) = box21109_10_gram13_run32 :=
  run_from_eq row21109Orientation.signs 32 2 0x9076a05496409076964090769640907696409076605276216521964061406052654365216340614090b7b087b175b283b083b57374536052803282716521614075207120 box21109_10_gram13_run0_eq (box21109_10_gram13_run32_eq)

private def box21109_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram13_run32 0 0 1 2 (79130168023883) false).map Grid.toRows)
private def box21109_10_gram13_left : Option (Grid 12) := box21109_10_gram13_leftRows.map Grid.ofRows
private theorem box21109_10_gram13_left_eq : splitChild? row21109Orientation.signs box21109_10_gram13_run32 0 0 1 2 (79130168023883) false = box21109_10_gram13_left := by decide +kernel

private def box21109_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram13_run32 0 0 1 2 (79130168023883) true).map Grid.toRows)
private def box21109_10_gram13_right : Option (Grid 12) := box21109_10_gram13_rightRows.map Grid.ofRows
private theorem box21109_10_gram13_right_eq : splitChild? row21109Orientation.signs box21109_10_gram13_run32 0 0 1 2 (79130168023883) true = box21109_10_gram13_right := by decide +kernel

private def box21109_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram13_left.bind (run row21109Orientation.signs 27 0xa8b68621a69096406140a6b890768175a054a45382536052654275328132827154314231862176216521732153215021964071203210))).map Grid.toRows)
private def box21109_10_gram14_run0 : Option (Grid 12) := box21109_10_gram14_run0Rows.map Grid.ofRows
private theorem box21109_10_gram14_run0_eq : (box21109_10_gram13_left.bind (run row21109Orientation.signs 27 0xa8b68621a69096406140a6b890768175a054a45382536052654275328132827154314231862176216521732153215021964071203210)) = box21109_10_gram14_run0 := by decide +kernel

private theorem box21109_10_gram14_run : box21109_10_gram13_left.bind (run row21109Orientation.signs 27 0xa8b68621a69096406140a6b890768175a054a45382536052654275328132827154314231862176216521732153215021964071203210) = box21109_10_gram14_run0 :=
  box21109_10_gram14_run0_eq

def box21109_10_gram14 : Tree 12 := .close 27 0xa8b68621a69096406140a6b890768175a054a45382536052654275328132827154314231862176216521732153215021964071203210
private theorem box21109_10_gram14_checked : box21109_10_gram14.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box21109_10_gram14_run (by decide +kernel)

private def box21109_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram13_right.bind (run row21109Orientation.signs 32 0x61ba61b9a6b8a1b791b761b7b187a187b176b162764281327132b27182718621a69096406140b7a89076b1a574857385a054a793a783b573b1738253b3a2a38260527642654285327532813282715431423176216521732153215021a4909640712042103210))).map Grid.toRows)
private def box21109_10_gram15_run0 : Option (Grid 12) := box21109_10_gram15_run0Rows.map Grid.ofRows
private theorem box21109_10_gram15_run0_eq : (box21109_10_gram13_right.bind (run row21109Orientation.signs 32 0x61ba61b9a6b8a1b791b761b7b187a187b176b162764281327132b27182718621a69096406140b7a89076b1a574857385a054a793a783b573b1738253b3a2a38260527642654285327532813282715431423176216521732153215021a4909640712042103210)) = box21109_10_gram15_run0 := by decide +kernel

private def box21109_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram15_run0.bind (run row21109Orientation.signs 19 0x61ba61b9a6b8a1b791b761b7b187a187b176b162764281327132b27182718621a69096406140))).map Grid.toRows)
private def box21109_10_gram15_run32 : Option (Grid 12) := box21109_10_gram15_run32Rows.map Grid.ofRows
private theorem box21109_10_gram15_run32_eq : (box21109_10_gram15_run0.bind (run row21109Orientation.signs 19 0x61ba61b9a6b8a1b791b761b7b187a187b176b162764281327132b27182718621a69096406140)) = box21109_10_gram15_run32 := by decide +kernel

private theorem box21109_10_gram15_run : box21109_10_gram13_right.bind (run row21109Orientation.signs 51 0x61ba61b9a6b8a1b791b761b7b187a187b176b162764281327132b27182718621a69096406140b7a89076b1a574857385a054a793a783b573b1738253b3a2a38260527642654285327532813282715431423176216521732153215021a4909640712042103210) = box21109_10_gram15_run32 :=
  run_from_eq row21109Orientation.signs 32 19 0x61ba61b9a6b8a1b791b761b7b187a187b176b162764281327132b27182718621a69096406140b7a89076b1a574857385a054a793a783b573b1738253b3a2a38260527642654285327532813282715431423176216521732153215021a4909640712042103210 box21109_10_gram15_run0_eq (box21109_10_gram15_run32_eq)

def box21109_10_gram15 : Tree 12 := .close 51 0x61ba61b9a6b8a1b791b761b7b187a187b176b162764281327132b27182718621a69096406140b7a89076b1a574857385a054a793a783b573b1738253b3a2a38260527642654285327532813282715431423176216521732153215021a4909640712042103210
private theorem box21109_10_gram15_checked : box21109_10_gram15.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box21109_10_gram15_run (by decide +kernel)

def box21109_10_gram13 : Tree 12 := .split 34 0x9076a05496409076964090769640907696409076605276216521964061406052654365216340614090b7b087b175b283b083b57374536052803282716521614075207120 1 2 (79130168023883) box21109_10_gram14 box21109_10_gram15
private theorem box21109_10_gram13_checked : box21109_10_gram13.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box21109_10_gram13_run box21109_10_gram13_left_eq box21109_10_gram13_right_eq box21109_10_gram14_checked box21109_10_gram15_checked

private def box21109_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram12_right.bind (run row21109Orientation.signs 18 0x614060526521614065436052652163406140654360526521634061406052652161406543))).map Grid.toRows)
private def box21109_10_gram16_run0 : Option (Grid 12) := box21109_10_gram16_run0Rows.map Grid.ofRows
private theorem box21109_10_gram16_run0_eq : (box21109_10_gram12_right.bind (run row21109Orientation.signs 18 0x614060526521614065436052652163406140654360526521634061406052652161406543)) = box21109_10_gram16_run0 := by decide +kernel

private theorem box21109_10_gram16_run : box21109_10_gram12_right.bind (run row21109Orientation.signs 18 0x614060526521614065436052652163406140654360526521634061406052652161406543) = box21109_10_gram16_run0 :=
  box21109_10_gram16_run0_eq

private def box21109_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram16_run0 0 0 1 2 (79130168023883) false).map Grid.toRows)
private def box21109_10_gram16_left : Option (Grid 12) := box21109_10_gram16_leftRows.map Grid.ofRows
private theorem box21109_10_gram16_left_eq : splitChild? row21109Orientation.signs box21109_10_gram16_run0 0 0 1 2 (79130168023883) false = box21109_10_gram16_left := by decide +kernel

private def box21109_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram16_run0 0 0 1 2 (79130168023883) true).map Grid.toRows)
private def box21109_10_gram16_right : Option (Grid 12) := box21109_10_gram16_rightRows.map Grid.ofRows
private theorem box21109_10_gram16_right_eq : splitChild? row21109Orientation.signs box21109_10_gram16_run0 0 0 1 2 (79130168023883) true = box21109_10_gram16_right := by decide +kernel

private def box21109_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram16_left.bind (run row21109Orientation.signs 32 0x8152813282618621614086baa6b86052813282718621a640614086baa6b8a054a4538253654363526052654281328671827154314231a6217621652153215021712042103210))).map Grid.toRows)
private def box21109_10_gram17_run0 : Option (Grid 12) := box21109_10_gram17_run0Rows.map Grid.ofRows
private theorem box21109_10_gram17_run0_eq : (box21109_10_gram16_left.bind (run row21109Orientation.signs 32 0x8152813282618621614086baa6b86052813282718621a640614086baa6b8a054a4538253654363526052654281328671827154314231a6217621652153215021712042103210)) = box21109_10_gram17_run0 := by decide +kernel

private def box21109_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram17_run0.bind (run row21109Orientation.signs 3 0x815281328261))).map Grid.toRows)
private def box21109_10_gram17_run32 : Option (Grid 12) := box21109_10_gram17_run32Rows.map Grid.ofRows
private theorem box21109_10_gram17_run32_eq : (box21109_10_gram17_run0.bind (run row21109Orientation.signs 3 0x815281328261)) = box21109_10_gram17_run32 := by decide +kernel

private theorem box21109_10_gram17_run : box21109_10_gram16_left.bind (run row21109Orientation.signs 35 0x8152813282618621614086baa6b86052813282718621a640614086baa6b8a054a4538253654363526052654281328671827154314231a6217621652153215021712042103210) = box21109_10_gram17_run32 :=
  run_from_eq row21109Orientation.signs 32 3 0x8152813282618621614086baa6b86052813282718621a640614086baa6b8a054a4538253654363526052654281328671827154314231a6217621652153215021712042103210 box21109_10_gram17_run0_eq (box21109_10_gram17_run32_eq)

def box21109_10_gram17 : Tree 12 := .close 35 0x8152813282618621614086baa6b86052813282718621a640614086baa6b8a054a4538253654363526052654281328671827154314231a6217621652153215021712042103210
private theorem box21109_10_gram17_checked : box21109_10_gram17.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box21109_10_gram17_run (by decide +kernel)

private def box21109_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram16_right.bind (run row21109Orientation.signs 32 0xa8b68621a690964086baa6b890b7b064b083b3a28132803286718271b26186217621a6406140b7a8b497b4a5b1a5b175a054a793b283b5737453a2538253805360526542a7327532a432a13281328271543142316521732153215021712042103210))).map Grid.toRows)
private def box21109_10_gram18_run0 : Option (Grid 12) := box21109_10_gram18_run0Rows.map Grid.ofRows
private theorem box21109_10_gram18_run0_eq : (box21109_10_gram16_right.bind (run row21109Orientation.signs 32 0xa8b68621a690964086baa6b890b7b064b083b3a28132803286718271b26186217621a6406140b7a8b497b4a5b1a5b175a054a793b283b5737453a2538253805360526542a7327532a432a13281328271543142316521732153215021712042103210)) = box21109_10_gram18_run0 := by decide +kernel

private def box21109_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram18_run0.bind (run row21109Orientation.signs 17 0xa8b68621a690964086baa6b890b7b064b083b3a28132803286718271b26186217621))).map Grid.toRows)
private def box21109_10_gram18_run32 : Option (Grid 12) := box21109_10_gram18_run32Rows.map Grid.ofRows
private theorem box21109_10_gram18_run32_eq : (box21109_10_gram18_run0.bind (run row21109Orientation.signs 17 0xa8b68621a690964086baa6b890b7b064b083b3a28132803286718271b26186217621)) = box21109_10_gram18_run32 := by decide +kernel

private theorem box21109_10_gram18_run : box21109_10_gram16_right.bind (run row21109Orientation.signs 49 0xa8b68621a690964086baa6b890b7b064b083b3a28132803286718271b26186217621a6406140b7a8b497b4a5b1a5b175a054a793b283b5737453a2538253805360526542a7327532a432a13281328271543142316521732153215021712042103210) = box21109_10_gram18_run32 :=
  run_from_eq row21109Orientation.signs 32 17 0xa8b68621a690964086baa6b890b7b064b083b3a28132803286718271b26186217621a6406140b7a8b497b4a5b1a5b175a054a793b283b5737453a2538253805360526542a7327532a432a13281328271543142316521732153215021712042103210 box21109_10_gram18_run0_eq (box21109_10_gram18_run32_eq)

def box21109_10_gram18 : Tree 12 := .close 49 0xa8b68621a690964086baa6b890b7b064b083b3a28132803286718271b26186217621a6406140b7a8b497b4a5b1a5b175a054a793b283b5737453a2538253805360526542a7327532a432a13281328271543142316521732153215021712042103210
private theorem box21109_10_gram18_checked : box21109_10_gram18.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box21109_10_gram18_run (by decide +kernel)

def box21109_10_gram16 : Tree 12 := .split 18 0x614060526521614065436052652163406140654360526521634061406052652161406543 1 2 (79130168023883) box21109_10_gram17 box21109_10_gram18
private theorem box21109_10_gram16_checked : box21109_10_gram16.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box21109_10_gram16_run box21109_10_gram16_left_eq box21109_10_gram16_right_eq box21109_10_gram17_checked box21109_10_gram18_checked

def box21109_10_gram12 : Tree 12 := .split 9 0x7385b3758253a432a1325321732042103210 0 7 (167717227229170) box21109_10_gram13 box21109_10_gram16
private theorem box21109_10_gram12_checked : box21109_10_gram12.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box21109_10_gram12_run box21109_10_gram12_left_eq box21109_10_gram12_right_eq box21109_10_gram13_checked box21109_10_gram16_checked

def box21109_10_gram10 : Tree 12 := .split 0 0x0 1 2 (71632725077208) box21109_10_gram11 box21109_10_gram12
private theorem box21109_10_gram10_checked : box21109_10_gram10.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box21109_10_gram10_run box21109_10_gram10_left_eq box21109_10_gram10_right_eq box21109_10_gram11_checked box21109_10_gram12_checked

def box21109_10_gram6 : Tree 12 := .split 5 0x65436340605265436340 0 7 (159468675507890) box21109_10_gram7 box21109_10_gram10
private theorem box21109_10_gram6_checked : box21109_10_gram6.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box21109_10_gram6_run box21109_10_gram6_left_eq box21109_10_gram6_right_eq box21109_10_gram7_checked box21109_10_gram10_checked

private theorem box21109_10_gram19_run : box21109_10_gram5_right.bind (run row21109Orientation.signs 0 0x0) = box21109_10_gram5_right :=
  run_from_zero row21109Orientation.signs 0 box21109_10_gram5_right

private def box21109_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram5_right 0 0 0 7 (192462882393012) false).map Grid.toRows)
private def box21109_10_gram19_left : Option (Grid 12) := box21109_10_gram19_leftRows.map Grid.ofRows
private theorem box21109_10_gram19_left_eq : splitChild? row21109Orientation.signs box21109_10_gram5_right 0 0 0 7 (192462882393012) false = box21109_10_gram19_left := by decide +kernel

private def box21109_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram5_right 0 0 0 7 (192462882393012) true).map Grid.toRows)
private def box21109_10_gram19_right : Option (Grid 12) := box21109_10_gram19_rightRows.map Grid.ofRows
private theorem box21109_10_gram19_right_eq : splitChild? row21109Orientation.signs box21109_10_gram5_right 0 0 0 7 (192462882393012) true = box21109_10_gram19_right := by decide +kernel

private theorem box21109_10_gram20_run : box21109_10_gram19_left.bind (run row21109Orientation.signs 0 0x0) = box21109_10_gram19_left :=
  run_from_zero row21109Orientation.signs 0 box21109_10_gram19_left

private def box21109_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram19_left 0 0 1 2 (71632725077208) false).map Grid.toRows)
private def box21109_10_gram20_left : Option (Grid 12) := box21109_10_gram20_leftRows.map Grid.ofRows
private theorem box21109_10_gram20_left_eq : splitChild? row21109Orientation.signs box21109_10_gram19_left 0 0 1 2 (71632725077208) false = box21109_10_gram20_left := by decide +kernel

private def box21109_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram19_left 0 0 1 2 (71632725077208) true).map Grid.toRows)
private def box21109_10_gram20_right : Option (Grid 12) := box21109_10_gram20_rightRows.map Grid.ofRows
private theorem box21109_10_gram20_right_eq : splitChild? row21109Orientation.signs box21109_10_gram19_left 0 0 1 2 (71632725077208) true = box21109_10_gram20_right := by decide +kernel

private def box21109_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram20_left.bind (run row21109Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21109_10_gram21_run0 : Option (Grid 12) := box21109_10_gram21_run0Rows.map Grid.ofRows
private theorem box21109_10_gram21_run0_eq : (box21109_10_gram20_left.bind (run row21109Orientation.signs 2 0x10323251)) = box21109_10_gram21_run0 := by decide +kernel

private theorem box21109_10_gram21_run : box21109_10_gram20_left.bind (run row21109Orientation.signs 2 0x10323251) = box21109_10_gram21_run0 :=
  box21109_10_gram21_run0_eq

def box21109_10_gram21 : Tree 12 := .close 2 0x10323251
private theorem box21109_10_gram21_checked : box21109_10_gram21.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box21109_10_gram21_run (by decide +kernel)

private theorem box21109_10_gram22_run : box21109_10_gram20_right.bind (run row21109Orientation.signs 0 0x0) = box21109_10_gram20_right :=
  run_from_zero row21109Orientation.signs 0 box21109_10_gram20_right

private def box21109_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram20_right 0 0 0 7 (184214330671731) false).map Grid.toRows)
private def box21109_10_gram22_left : Option (Grid 12) := box21109_10_gram22_leftRows.map Grid.ofRows
private theorem box21109_10_gram22_left_eq : splitChild? row21109Orientation.signs box21109_10_gram20_right 0 0 0 7 (184214330671731) false = box21109_10_gram22_left := by decide +kernel

private def box21109_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram20_right 0 0 0 7 (184214330671731) true).map Grid.toRows)
private def box21109_10_gram22_right : Option (Grid 12) := box21109_10_gram22_rightRows.map Grid.ofRows
private theorem box21109_10_gram22_right_eq : splitChild? row21109Orientation.signs box21109_10_gram20_right 0 0 0 7 (184214330671731) true = box21109_10_gram22_right := by decide +kernel

private def box21109_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram22_left.bind (run row21109Orientation.signs 19 0x6140605265216140654360526521634061406052652165436340614060526521654363406140))).map Grid.toRows)
private def box21109_10_gram23_run0 : Option (Grid 12) := box21109_10_gram23_run0Rows.map Grid.ofRows
private theorem box21109_10_gram23_run0_eq : (box21109_10_gram22_left.bind (run row21109Orientation.signs 19 0x6140605265216140654360526521634061406052652165436340614060526521654363406140)) = box21109_10_gram23_run0 := by decide +kernel

private theorem box21109_10_gram23_run : box21109_10_gram22_left.bind (run row21109Orientation.signs 19 0x6140605265216140654360526521634061406052652165436340614060526521654363406140) = box21109_10_gram23_run0 :=
  box21109_10_gram23_run0_eq

private def box21109_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram23_run0 0 0 1 2 (79130168023883) false).map Grid.toRows)
private def box21109_10_gram23_left : Option (Grid 12) := box21109_10_gram23_leftRows.map Grid.ofRows
private theorem box21109_10_gram23_left_eq : splitChild? row21109Orientation.signs box21109_10_gram23_run0 0 0 1 2 (79130168023883) false = box21109_10_gram23_left := by decide +kernel

private def box21109_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram23_run0 0 0 1 2 (79130168023883) true).map Grid.toRows)
private def box21109_10_gram23_right : Option (Grid 12) := box21109_10_gram23_rightRows.map Grid.ofRows
private theorem box21109_10_gram23_right_eq : splitChild? row21109Orientation.signs box21109_10_gram23_run0 0 0 1 2 (79130168023883) true = box21109_10_gram23_right := by decide +kernel

private def box21109_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram23_left.bind (run row21109Orientation.signs 19 0xa8b686717621a6406140a6b8a054a45360526542813286718271543176215321502171204210))).map Grid.toRows)
private def box21109_10_gram24_run0 : Option (Grid 12) := box21109_10_gram24_run0Rows.map Grid.ofRows
private theorem box21109_10_gram24_run0_eq : (box21109_10_gram23_left.bind (run row21109Orientation.signs 19 0xa8b686717621a6406140a6b8a054a45360526542813286718271543176215321502171204210)) = box21109_10_gram24_run0 := by decide +kernel

private theorem box21109_10_gram24_run : box21109_10_gram23_left.bind (run row21109Orientation.signs 19 0xa8b686717621a6406140a6b8a054a45360526542813286718271543176215321502171204210) = box21109_10_gram24_run0 :=
  box21109_10_gram24_run0_eq

def box21109_10_gram24 : Tree 12 := .close 19 0xa8b686717621a6406140a6b8a054a45360526542813286718271543176215321502171204210
private theorem box21109_10_gram24_checked : box21109_10_gram24.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box21109_10_gram24_run (by decide +kernel)

private def box21109_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram23_right.bind (run row21109Orientation.signs 32 0xa264a453a253a382a462a3428271a2618261a460614086baa6b8a187a0546052813286718271a75176216521a460a640614086baa6b8a187a0546052a432813286718271a75176216521a460a64061405410a6b8a187a054a25360526542a7327532a4328132867182715431423176216521732153215021712042103210))).map Grid.toRows)
private def box21109_10_gram25_run0 : Option (Grid 12) := box21109_10_gram25_run0Rows.map Grid.ofRows
private theorem box21109_10_gram25_run0_eq : (box21109_10_gram23_right.bind (run row21109Orientation.signs 32 0xa264a453a253a382a462a3428271a2618261a460614086baa6b8a187a0546052813286718271a75176216521a460a640614086baa6b8a187a0546052a432813286718271a75176216521a460a64061405410a6b8a187a054a25360526542a7327532a4328132867182715431423176216521732153215021712042103210)) = box21109_10_gram25_run0 := by decide +kernel

private def box21109_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram25_run0.bind (run row21109Orientation.signs 31 0xa264a453a253a382a462a3428271a2618261a460614086baa6b8a187a0546052813286718271a75176216521a460a640614086baa6b8a187a0546052a432))).map Grid.toRows)
private def box21109_10_gram25_run32 : Option (Grid 12) := box21109_10_gram25_run32Rows.map Grid.ofRows
private theorem box21109_10_gram25_run32_eq : (box21109_10_gram25_run0.bind (run row21109Orientation.signs 31 0xa264a453a253a382a462a3428271a2618261a460614086baa6b8a187a0546052813286718271a75176216521a460a640614086baa6b8a187a0546052a432)) = box21109_10_gram25_run32 := by decide +kernel

private theorem box21109_10_gram25_run : box21109_10_gram23_right.bind (run row21109Orientation.signs 63 0xa264a453a253a382a462a3428271a2618261a460614086baa6b8a187a0546052813286718271a75176216521a460a640614086baa6b8a187a0546052a432813286718271a75176216521a460a64061405410a6b8a187a054a25360526542a7327532a4328132867182715431423176216521732153215021712042103210) = box21109_10_gram25_run32 :=
  run_from_eq row21109Orientation.signs 32 31 0xa264a453a253a382a462a3428271a2618261a460614086baa6b8a187a0546052813286718271a75176216521a460a640614086baa6b8a187a0546052a432813286718271a75176216521a460a64061405410a6b8a187a054a25360526542a7327532a4328132867182715431423176216521732153215021712042103210 box21109_10_gram25_run0_eq (box21109_10_gram25_run32_eq)

def box21109_10_gram25 : Tree 12 := .close 63 0xa264a453a253a382a462a3428271a2618261a460614086baa6b8a187a0546052813286718271a75176216521a460a640614086baa6b8a187a0546052a432813286718271a75176216521a460a64061405410a6b8a187a054a25360526542a7327532a4328132867182715431423176216521732153215021712042103210
private theorem box21109_10_gram25_checked : box21109_10_gram25.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box21109_10_gram25_run (by decide +kernel)

def box21109_10_gram23 : Tree 12 := .split 19 0x6140605265216140654360526521634061406052652165436340614060526521654363406140 1 2 (79130168023883) box21109_10_gram24 box21109_10_gram25
private theorem box21109_10_gram23_checked : box21109_10_gram23.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box21109_10_gram23_run box21109_10_gram23_left_eq box21109_10_gram23_right_eq box21109_10_gram24_checked box21109_10_gram25_checked

private def box21109_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram22_right.bind (run row21109Orientation.signs 2 0x65436340))).map Grid.toRows)
private def box21109_10_gram26_run0 : Option (Grid 12) := box21109_10_gram26_run0Rows.map Grid.ofRows
private theorem box21109_10_gram26_run0_eq : (box21109_10_gram22_right.bind (run row21109Orientation.signs 2 0x65436340)) = box21109_10_gram26_run0 := by decide +kernel

private theorem box21109_10_gram26_run : box21109_10_gram22_right.bind (run row21109Orientation.signs 2 0x65436340) = box21109_10_gram26_run0 :=
  box21109_10_gram26_run0_eq

private def box21109_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram26_run0 0 0 1 2 (79130168023883) false).map Grid.toRows)
private def box21109_10_gram26_left : Option (Grid 12) := box21109_10_gram26_leftRows.map Grid.ofRows
private theorem box21109_10_gram26_left_eq : splitChild? row21109Orientation.signs box21109_10_gram26_run0 0 0 1 2 (79130168023883) false = box21109_10_gram26_left := by decide +kernel

private def box21109_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram26_run0 0 0 1 2 (79130168023883) true).map Grid.toRows)
private def box21109_10_gram26_right : Option (Grid 12) := box21109_10_gram26_rightRows.map Grid.ofRows
private theorem box21109_10_gram26_right_eq : splitChild? row21109Orientation.signs box21109_10_gram26_run0 0 0 1 2 (79130168023883) true = box21109_10_gram26_right := by decide +kernel

private def box21109_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram26_left.bind (run row21109Orientation.signs 17 0xa8b686717621a6406140a6b8a054a453605265428671543176215321502171204210))).map Grid.toRows)
private def box21109_10_gram27_run0 : Option (Grid 12) := box21109_10_gram27_run0Rows.map Grid.ofRows
private theorem box21109_10_gram27_run0_eq : (box21109_10_gram26_left.bind (run row21109Orientation.signs 17 0xa8b686717621a6406140a6b8a054a453605265428671543176215321502171204210)) = box21109_10_gram27_run0 := by decide +kernel

private theorem box21109_10_gram27_run : box21109_10_gram26_left.bind (run row21109Orientation.signs 17 0xa8b686717621a6406140a6b8a054a453605265428671543176215321502171204210) = box21109_10_gram27_run0 :=
  box21109_10_gram27_run0_eq

def box21109_10_gram27 : Tree 12 := .close 17 0xa8b686717621a6406140a6b8a054a453605265428671543176215321502171204210
private theorem box21109_10_gram27_checked : box21109_10_gram27.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box21109_10_gram27_run (by decide +kernel)

private def box21109_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram26_right.bind (run row21109Orientation.signs 29 0xa8b686717621a640614086baa6b86052a43281328671827176216521a6406140a054a25360526542a43281328271543142315321502171203210))).map Grid.toRows)
private def box21109_10_gram28_run0 : Option (Grid 12) := box21109_10_gram28_run0Rows.map Grid.ofRows
private theorem box21109_10_gram28_run0_eq : (box21109_10_gram26_right.bind (run row21109Orientation.signs 29 0xa8b686717621a640614086baa6b86052a43281328671827176216521a6406140a054a25360526542a43281328271543142315321502171203210)) = box21109_10_gram28_run0 := by decide +kernel

private theorem box21109_10_gram28_run : box21109_10_gram26_right.bind (run row21109Orientation.signs 29 0xa8b686717621a640614086baa6b86052a43281328671827176216521a6406140a054a25360526542a43281328271543142315321502171203210) = box21109_10_gram28_run0 :=
  box21109_10_gram28_run0_eq

def box21109_10_gram28 : Tree 12 := .close 29 0xa8b686717621a640614086baa6b86052a43281328671827176216521a6406140a054a25360526542a43281328271543142315321502171203210
private theorem box21109_10_gram28_checked : box21109_10_gram28.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box21109_10_gram28_run (by decide +kernel)

def box21109_10_gram26 : Tree 12 := .split 2 0x65436340 1 2 (79130168023883) box21109_10_gram27 box21109_10_gram28
private theorem box21109_10_gram26_checked : box21109_10_gram26.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box21109_10_gram26_run box21109_10_gram26_left_eq box21109_10_gram26_right_eq box21109_10_gram27_checked box21109_10_gram28_checked

def box21109_10_gram22 : Tree 12 := .split 0 0x0 0 7 (184214330671731) box21109_10_gram23 box21109_10_gram26
private theorem box21109_10_gram22_checked : box21109_10_gram22.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box21109_10_gram22_run box21109_10_gram22_left_eq box21109_10_gram22_right_eq box21109_10_gram23_checked box21109_10_gram26_checked

def box21109_10_gram20 : Tree 12 := .split 0 0x0 1 2 (71632725077208) box21109_10_gram21 box21109_10_gram22
private theorem box21109_10_gram20_checked : box21109_10_gram20.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box21109_10_gram20_run box21109_10_gram20_left_eq box21109_10_gram20_right_eq box21109_10_gram21_checked box21109_10_gram22_checked

private def box21109_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram19_right.bind (run row21109Orientation.signs 9 0x654363406140605265436340605265436340))).map Grid.toRows)
private def box21109_10_gram29_run0 : Option (Grid 12) := box21109_10_gram29_run0Rows.map Grid.ofRows
private theorem box21109_10_gram29_run0_eq : (box21109_10_gram19_right.bind (run row21109Orientation.signs 9 0x654363406140605265436340605265436340)) = box21109_10_gram29_run0 := by decide +kernel

private theorem box21109_10_gram29_run : box21109_10_gram19_right.bind (run row21109Orientation.signs 9 0x654363406140605265436340605265436340) = box21109_10_gram29_run0 :=
  box21109_10_gram29_run0_eq

private def box21109_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram29_run0 0 0 1 2 (71632725077208) false).map Grid.toRows)
private def box21109_10_gram29_left : Option (Grid 12) := box21109_10_gram29_leftRows.map Grid.ofRows
private theorem box21109_10_gram29_left_eq : splitChild? row21109Orientation.signs box21109_10_gram29_run0 0 0 1 2 (71632725077208) false = box21109_10_gram29_left := by decide +kernel

private def box21109_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram29_run0 0 0 1 2 (71632725077208) true).map Grid.toRows)
private def box21109_10_gram29_right : Option (Grid 12) := box21109_10_gram29_rightRows.map Grid.ofRows
private theorem box21109_10_gram29_right_eq : splitChild? row21109Orientation.signs box21109_10_gram29_run0 0 0 1 2 (71632725077208) true = box21109_10_gram29_right := by decide +kernel

private def box21109_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram29_left.bind (run row21109Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21109_10_gram30_run0 : Option (Grid 12) := box21109_10_gram30_run0Rows.map Grid.ofRows
private theorem box21109_10_gram30_run0_eq : (box21109_10_gram29_left.bind (run row21109Orientation.signs 2 0x10323251)) = box21109_10_gram30_run0 := by decide +kernel

private theorem box21109_10_gram30_run : box21109_10_gram29_left.bind (run row21109Orientation.signs 2 0x10323251) = box21109_10_gram30_run0 :=
  box21109_10_gram30_run0_eq

def box21109_10_gram30 : Tree 12 := .close 2 0x10323251
private theorem box21109_10_gram30_checked : box21109_10_gram30.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box21109_10_gram30_run (by decide +kernel)

private def box21109_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram29_right.bind (run row21109Orientation.signs 32 0x86baa6b8a054a04386b1a460a640a6b8b1a5a054a043a162605286b1b571a460a6406140a6b8b176b1a5a0546543a043a162605286b176b18671b57176216521a460a64063406140a6b8b1a5a0546543a043a162605281328671b571827176216521a4606340614086baa6b8b176b1a5a054b0836543a043a162605281328671827176216521a4606340614086baa6b8b576b3a5b584a05465436052867176216521a4606340614086baa6b8b486a0546543605281328671827176216521a4606340614086baa6b8a05465436052813286718271762165216340614086baa6b865436052813286718271762165216340614086baa6b865436052813286718271762165216340614086baa6b865436052a1328132867182717621652163406140541086baa6b88453a253654360527532a4328132867182717621652153215021712042103210))).map Grid.toRows)
private def box21109_10_gram31_run0 : Option (Grid 12) := box21109_10_gram31_run0Rows.map Grid.ofRows
private theorem box21109_10_gram31_run0_eq : (box21109_10_gram29_right.bind (run row21109Orientation.signs 32 0x86baa6b8a054a04386b1a460a640a6b8b1a5a054a043a162605286b1b571a460a6406140a6b8b176b1a5a0546543a043a162605286b176b18671b57176216521a460a64063406140a6b8b1a5a0546543a043a162605281328671b571827176216521a4606340614086baa6b8b176b1a5a054b0836543a043a162605281328671827176216521a4606340614086baa6b8b576b3a5b584a05465436052867176216521a4606340614086baa6b8b486a0546543605281328671827176216521a4606340614086baa6b8a05465436052813286718271762165216340614086baa6b865436052813286718271762165216340614086baa6b865436052813286718271762165216340614086baa6b865436052a1328132867182717621652163406140541086baa6b88453a253654360527532a4328132867182717621652153215021712042103210)) = box21109_10_gram31_run0 := by decide +kernel

private def box21109_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram31_run0.bind (run row21109Orientation.signs 32 0x86baa6b8a054a04386b1a460a640a6b8b1a5a054a043a162605286b1b571a460a6406140a6b8b176b1a5a0546543a043a162605286b176b18671b57176216521a460a64063406140a6b8b1a5a0546543a043a162605281328671b571827176216521a4606340614086baa6b8b176b1a5a054b0836543a043a162605281328671827176216521a4606340614086baa6b8b576b3a5b584a05465436052867176216521a4606340614086baa6b8b486a0546543605281328671827176216521a4606340614086baa6b8a05465436052813286718271762165216340614086baa6b865436052813286718271762165216340614086baa6b865436052813286718271762165216340))).map Grid.toRows)
private def box21109_10_gram31_run32 : Option (Grid 12) := box21109_10_gram31_run32Rows.map Grid.ofRows
private theorem box21109_10_gram31_run32_eq : (box21109_10_gram31_run0.bind (run row21109Orientation.signs 32 0x86baa6b8a054a04386b1a460a640a6b8b1a5a054a043a162605286b1b571a460a6406140a6b8b176b1a5a0546543a043a162605286b176b18671b57176216521a460a64063406140a6b8b1a5a0546543a043a162605281328671b571827176216521a4606340614086baa6b8b176b1a5a054b0836543a043a162605281328671827176216521a4606340614086baa6b8b576b3a5b584a05465436052867176216521a4606340614086baa6b8b486a0546543605281328671827176216521a4606340614086baa6b8a05465436052813286718271762165216340614086baa6b865436052813286718271762165216340614086baa6b865436052813286718271762165216340)) = box21109_10_gram31_run32 := by decide +kernel

private def box21109_10_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram31_run32.bind (run row21109Orientation.signs 32 0x86baa6b8a054a04386b1a460a640a6b8b1a5a054a043a162605286b1b571a460a6406140a6b8b176b1a5a0546543a043a162605286b176b18671b57176216521a460a64063406140a6b8b1a5a0546543a043a162605281328671b571827176216521a4606340614086baa6b8b176b1a5a054b0836543a043a162605281328671827176216521a4606340614086baa6b8b576b3a5b584a05465436052867176216521a4606340614086baa6b8b486a0546543605281328671827176216521a4606340614086ba))).map Grid.toRows)
private def box21109_10_gram31_run64 : Option (Grid 12) := box21109_10_gram31_run64Rows.map Grid.ofRows
private theorem box21109_10_gram31_run64_eq : (box21109_10_gram31_run32.bind (run row21109Orientation.signs 32 0x86baa6b8a054a04386b1a460a640a6b8b1a5a054a043a162605286b1b571a460a6406140a6b8b176b1a5a0546543a043a162605286b176b18671b57176216521a460a64063406140a6b8b1a5a0546543a043a162605281328671b571827176216521a4606340614086baa6b8b176b1a5a054b0836543a043a162605281328671827176216521a4606340614086baa6b8b576b3a5b584a05465436052867176216521a4606340614086baa6b8b486a0546543605281328671827176216521a4606340614086ba)) = box21109_10_gram31_run64 := by decide +kernel

private def box21109_10_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram31_run64.bind (run row21109Orientation.signs 32 0x86baa6b8a054a04386b1a460a640a6b8b1a5a054a043a162605286b1b571a460a6406140a6b8b176b1a5a0546543a043a162605286b176b18671b57176216521a460a64063406140a6b8b1a5a0546543a043a162605281328671b571827176216521a4606340614086baa6b8b176b1a5a054b0836543a043a162605281328671827176216521))).map Grid.toRows)
private def box21109_10_gram31_run96 : Option (Grid 12) := box21109_10_gram31_run96Rows.map Grid.ofRows
private theorem box21109_10_gram31_run96_eq : (box21109_10_gram31_run64.bind (run row21109Orientation.signs 32 0x86baa6b8a054a04386b1a460a640a6b8b1a5a054a043a162605286b1b571a460a6406140a6b8b176b1a5a0546543a043a162605286b176b18671b57176216521a460a64063406140a6b8b1a5a0546543a043a162605281328671b571827176216521a4606340614086baa6b8b176b1a5a054b0836543a043a162605281328671827176216521)) = box21109_10_gram31_run96 := by decide +kernel

private def box21109_10_gram31_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram31_run96.bind (run row21109Orientation.signs 32 0x86baa6b8a054a04386b1a460a640a6b8b1a5a054a043a162605286b1b571a460a6406140a6b8b176b1a5a0546543a043a162605286b176b18671b57176216521a460a6406340))).map Grid.toRows)
private def box21109_10_gram31_run128 : Option (Grid 12) := box21109_10_gram31_run128Rows.map Grid.ofRows
private theorem box21109_10_gram31_run128_eq : (box21109_10_gram31_run96.bind (run row21109Orientation.signs 32 0x86baa6b8a054a04386b1a460a640a6b8b1a5a054a043a162605286b1b571a460a6406140a6b8b176b1a5a0546543a043a162605286b176b18671b57176216521a460a6406340)) = box21109_10_gram31_run128 := by decide +kernel

private def box21109_10_gram31_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram31_run128.bind (run row21109Orientation.signs 3 0x86baa6b8a054))).map Grid.toRows)
private def box21109_10_gram31_run160 : Option (Grid 12) := box21109_10_gram31_run160Rows.map Grid.ofRows
private theorem box21109_10_gram31_run160_eq : (box21109_10_gram31_run128.bind (run row21109Orientation.signs 3 0x86baa6b8a054)) = box21109_10_gram31_run160 := by decide +kernel

private theorem box21109_10_gram31_run : box21109_10_gram29_right.bind (run row21109Orientation.signs 163 0x86baa6b8a054a04386b1a460a640a6b8b1a5a054a043a162605286b1b571a460a6406140a6b8b176b1a5a0546543a043a162605286b176b18671b57176216521a460a64063406140a6b8b1a5a0546543a043a162605281328671b571827176216521a4606340614086baa6b8b176b1a5a054b0836543a043a162605281328671827176216521a4606340614086baa6b8b576b3a5b584a05465436052867176216521a4606340614086baa6b8b486a0546543605281328671827176216521a4606340614086baa6b8a05465436052813286718271762165216340614086baa6b865436052813286718271762165216340614086baa6b865436052813286718271762165216340614086baa6b865436052a1328132867182717621652163406140541086baa6b88453a253654360527532a4328132867182717621652153215021712042103210) = box21109_10_gram31_run160 :=
  run_from_eq row21109Orientation.signs 32 131 0x86baa6b8a054a04386b1a460a640a6b8b1a5a054a043a162605286b1b571a460a6406140a6b8b176b1a5a0546543a043a162605286b176b18671b57176216521a460a64063406140a6b8b1a5a0546543a043a162605281328671b571827176216521a4606340614086baa6b8b176b1a5a054b0836543a043a162605281328671827176216521a4606340614086baa6b8b576b3a5b584a05465436052867176216521a4606340614086baa6b8b486a0546543605281328671827176216521a4606340614086baa6b8a05465436052813286718271762165216340614086baa6b865436052813286718271762165216340614086baa6b865436052813286718271762165216340614086baa6b865436052a1328132867182717621652163406140541086baa6b88453a253654360527532a4328132867182717621652153215021712042103210 box21109_10_gram31_run0_eq (run_from_eq row21109Orientation.signs 32 99 0x86baa6b8a054a04386b1a460a640a6b8b1a5a054a043a162605286b1b571a460a6406140a6b8b176b1a5a0546543a043a162605286b176b18671b57176216521a460a64063406140a6b8b1a5a0546543a043a162605281328671b571827176216521a4606340614086baa6b8b176b1a5a054b0836543a043a162605281328671827176216521a4606340614086baa6b8b576b3a5b584a05465436052867176216521a4606340614086baa6b8b486a0546543605281328671827176216521a4606340614086baa6b8a05465436052813286718271762165216340614086baa6b865436052813286718271762165216340614086baa6b865436052813286718271762165216340 box21109_10_gram31_run32_eq (run_from_eq row21109Orientation.signs 32 67 0x86baa6b8a054a04386b1a460a640a6b8b1a5a054a043a162605286b1b571a460a6406140a6b8b176b1a5a0546543a043a162605286b176b18671b57176216521a460a64063406140a6b8b1a5a0546543a043a162605281328671b571827176216521a4606340614086baa6b8b176b1a5a054b0836543a043a162605281328671827176216521a4606340614086baa6b8b576b3a5b584a05465436052867176216521a4606340614086baa6b8b486a0546543605281328671827176216521a4606340614086ba box21109_10_gram31_run64_eq (run_from_eq row21109Orientation.signs 32 35 0x86baa6b8a054a04386b1a460a640a6b8b1a5a054a043a162605286b1b571a460a6406140a6b8b176b1a5a0546543a043a162605286b176b18671b57176216521a460a64063406140a6b8b1a5a0546543a043a162605281328671b571827176216521a4606340614086baa6b8b176b1a5a054b0836543a043a162605281328671827176216521 box21109_10_gram31_run96_eq (run_from_eq row21109Orientation.signs 32 3 0x86baa6b8a054a04386b1a460a640a6b8b1a5a054a043a162605286b1b571a460a6406140a6b8b176b1a5a0546543a043a162605286b176b18671b57176216521a460a6406340 box21109_10_gram31_run128_eq (box21109_10_gram31_run160_eq)))))

private def box21109_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram31_run160 0 0 0 7 (200711434114292) false).map Grid.toRows)
private def box21109_10_gram31_left : Option (Grid 12) := box21109_10_gram31_leftRows.map Grid.ofRows
private theorem box21109_10_gram31_left_eq : splitChild? row21109Orientation.signs box21109_10_gram31_run160 0 0 0 7 (200711434114292) false = box21109_10_gram31_left := by decide +kernel

private def box21109_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram31_run160 0 0 0 7 (200711434114292) true).map Grid.toRows)
private def box21109_10_gram31_right : Option (Grid 12) := box21109_10_gram31_rightRows.map Grid.ofRows
private theorem box21109_10_gram31_right_eq : splitChild? row21109Orientation.signs box21109_10_gram31_run160 0 0 0 7 (200711434114292) true = box21109_10_gram31_right := by decide +kernel

private def box21109_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram31_left.bind (run row21109Orientation.signs 32 0xa0949074a043a46274627681a261a640614086ba74a9a6b890b742a6a05460a2a13281328271a261b061a760a460a64086baa6b8b176b1a5a054a043a1628671b571a460a64086baa6b8a054a043813276b186718271a460a6407120))).map Grid.toRows)
private def box21109_10_gram32_run0 : Option (Grid 12) := box21109_10_gram32_run0Rows.map Grid.ofRows
private theorem box21109_10_gram32_run0_eq : (box21109_10_gram31_left.bind (run row21109Orientation.signs 32 0xa0949074a043a46274627681a261a640614086ba74a9a6b890b742a6a05460a2a13281328271a261b061a760a460a64086baa6b8b176b1a5a054a043a1628671b571a460a64086baa6b8a054a043813276b186718271a460a6407120)) = box21109_10_gram32_run0 := by decide +kernel

private def box21109_10_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram32_run0.bind (run row21109Orientation.signs 14 0xa0949074a043a46274627681a261a640614086ba74a9a6b890b742a6))).map Grid.toRows)
private def box21109_10_gram32_run32 : Option (Grid 12) := box21109_10_gram32_run32Rows.map Grid.ofRows
private theorem box21109_10_gram32_run32_eq : (box21109_10_gram32_run0.bind (run row21109Orientation.signs 14 0xa0949074a043a46274627681a261a640614086ba74a9a6b890b742a6)) = box21109_10_gram32_run32 := by decide +kernel

private theorem box21109_10_gram32_run : box21109_10_gram31_left.bind (run row21109Orientation.signs 46 0xa0949074a043a46274627681a261a640614086ba74a9a6b890b742a6a05460a2a13281328271a261b061a760a460a64086baa6b8b176b1a5a054a043a1628671b571a460a64086baa6b8a054a043813276b186718271a460a6407120) = box21109_10_gram32_run32 :=
  run_from_eq row21109Orientation.signs 32 14 0xa0949074a043a46274627681a261a640614086ba74a9a6b890b742a6a05460a2a13281328271a261b061a760a460a64086baa6b8b176b1a5a054a043a1628671b571a460a64086baa6b8a054a043813276b186718271a460a6407120 box21109_10_gram32_run0_eq (box21109_10_gram32_run32_eq)

def box21109_10_gram32 : Tree 12 := .close 46 0xa0949074a043a46274627681a261a640614086ba74a9a6b890b742a6a05460a2a13281328271a261b061a760a460a64086baa6b8b176b1a5a054a043a1628671b571a460a64086baa6b8a054a043813276b186718271a460a6407120
private theorem box21109_10_gram32_checked : box21109_10_gram32.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box21109_10_gram32_run (by decide +kernel)

private def box21109_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram31_right.bind (run row21109Orientation.signs 30 0xa8b686717621a640614086baa6b8a054a04360a2813286718271a261a460a64086baa6b8a054a043605281328671827176216521a460a64061407120))).map Grid.toRows)
private def box21109_10_gram33_run0 : Option (Grid 12) := box21109_10_gram33_run0Rows.map Grid.ofRows
private theorem box21109_10_gram33_run0_eq : (box21109_10_gram31_right.bind (run row21109Orientation.signs 30 0xa8b686717621a640614086baa6b8a054a04360a2813286718271a261a460a64086baa6b8a054a043605281328671827176216521a460a64061407120)) = box21109_10_gram33_run0 := by decide +kernel

private theorem box21109_10_gram33_run : box21109_10_gram31_right.bind (run row21109Orientation.signs 30 0xa8b686717621a640614086baa6b8a054a04360a2813286718271a261a460a64086baa6b8a054a043605281328671827176216521a460a64061407120) = box21109_10_gram33_run0 :=
  box21109_10_gram33_run0_eq

def box21109_10_gram33 : Tree 12 := .close 30 0xa8b686717621a640614086baa6b8a054a04360a2813286718271a261a460a64086baa6b8a054a043605281328671827176216521a460a64061407120
private theorem box21109_10_gram33_checked : box21109_10_gram33.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box21109_10_gram33_run (by decide +kernel)

def box21109_10_gram31 : Tree 12 := .split 163 0x86baa6b8a054a04386b1a460a640a6b8b1a5a054a043a162605286b1b571a460a6406140a6b8b176b1a5a0546543a043a162605286b176b18671b57176216521a460a64063406140a6b8b1a5a0546543a043a162605281328671b571827176216521a4606340614086baa6b8b176b1a5a054b0836543a043a162605281328671827176216521a4606340614086baa6b8b576b3a5b584a05465436052867176216521a4606340614086baa6b8b486a0546543605281328671827176216521a4606340614086baa6b8a05465436052813286718271762165216340614086baa6b865436052813286718271762165216340614086baa6b865436052813286718271762165216340614086baa6b865436052a1328132867182717621652163406140541086baa6b88453a253654360527532a4328132867182717621652153215021712042103210 0 7 (200711434114292) box21109_10_gram32 box21109_10_gram33
private theorem box21109_10_gram31_checked : box21109_10_gram31.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box21109_10_gram31_run box21109_10_gram31_left_eq box21109_10_gram31_right_eq box21109_10_gram32_checked box21109_10_gram33_checked

def box21109_10_gram29 : Tree 12 := .split 9 0x654363406140605265436340605265436340 1 2 (71632725077208) box21109_10_gram30 box21109_10_gram31
private theorem box21109_10_gram29_checked : box21109_10_gram29.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box21109_10_gram29_run box21109_10_gram29_left_eq box21109_10_gram29_right_eq box21109_10_gram30_checked box21109_10_gram31_checked

def box21109_10_gram19 : Tree 12 := .split 0 0x0 0 7 (192462882393012) box21109_10_gram20 box21109_10_gram29
private theorem box21109_10_gram19_checked : box21109_10_gram19.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box21109_10_gram19_run box21109_10_gram19_left_eq box21109_10_gram19_right_eq box21109_10_gram20_checked box21109_10_gram29_checked

def box21109_10_gram5 : Tree 12 := .split 11 0x5410738553215021a253215353213210215353213210 0 7 (175965778950451) box21109_10_gram6 box21109_10_gram19
theorem box21109_10_gram5_checked : box21109_10_gram5.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box21109_10_gram5_run box21109_10_gram5_left_eq box21109_10_gram5_right_eq box21109_10_gram6_checked box21109_10_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
