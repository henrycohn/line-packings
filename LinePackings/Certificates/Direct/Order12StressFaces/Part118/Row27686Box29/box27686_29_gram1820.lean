module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram1820_run : box27686_29_gram1819_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1819_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1819_left

private def box27686_29_gram1820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1819_left 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram1820_left : Option (Grid 12) := box27686_29_gram1820_leftRows.map Grid.ofRows
private theorem box27686_29_gram1820_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1819_left 0 0 1 7 (-40357871039510) false = box27686_29_gram1820_left := by decide +kernel

private def box27686_29_gram1820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1819_left 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram1820_right : Option (Grid 12) := box27686_29_gram1820_rightRows.map Grid.ofRows
private theorem box27686_29_gram1820_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1819_left 0 0 1 7 (-40357871039510) true = box27686_29_gram1820_right := by decide +kernel

private def box27686_29_gram1821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1820_left.bind (run row27686Orientation.signs 5 0x43a775a1a471a3717651))).map Grid.toRows)
private def box27686_29_gram1821_run0 : Option (Grid 12) := box27686_29_gram1821_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1821_run0_eq : (box27686_29_gram1820_left.bind (run row27686Orientation.signs 5 0x43a775a1a471a3717651)) = box27686_29_gram1821_run0 := by decide +kernel

private theorem box27686_29_gram1821_run : box27686_29_gram1820_left.bind (run row27686Orientation.signs 5 0x43a775a1a471a3717651) = box27686_29_gram1821_run0 :=
  box27686_29_gram1821_run0_eq

private def box27686_29_gram1821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1821_run0 0 0 3 7 (85988642750899) false).map Grid.toRows)
private def box27686_29_gram1821_left : Option (Grid 12) := box27686_29_gram1821_leftRows.map Grid.ofRows
private theorem box27686_29_gram1821_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1821_run0 0 0 3 7 (85988642750899) false = box27686_29_gram1821_left := by decide +kernel

private def box27686_29_gram1821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1821_run0 0 0 3 7 (85988642750899) true).map Grid.toRows)
private def box27686_29_gram1821_right : Option (Grid 12) := box27686_29_gram1821_rightRows.map Grid.ofRows
private theorem box27686_29_gram1821_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1821_run0 0 0 3 7 (85988642750899) true = box27686_29_gram1821_right := by decide +kernel

private def box27686_29_gram1822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1821_left.bind (run row27686Orientation.signs 14 0x984084a021738073637284a14031327087a3a073a371537143717031))).map Grid.toRows)
private def box27686_29_gram1822_run0 : Option (Grid 12) := box27686_29_gram1822_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1822_run0_eq : (box27686_29_gram1821_left.bind (run row27686Orientation.signs 14 0x984084a021738073637284a14031327087a3a073a371537143717031)) = box27686_29_gram1822_run0 := by decide +kernel

private theorem box27686_29_gram1822_run : box27686_29_gram1821_left.bind (run row27686Orientation.signs 14 0x984084a021738073637284a14031327087a3a073a371537143717031) = box27686_29_gram1822_run0 :=
  box27686_29_gram1822_run0_eq

private def box27686_29_gram1822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1822_run0 0 0 1 10 (102453057852047) false).map Grid.toRows)
private def box27686_29_gram1822_left : Option (Grid 12) := box27686_29_gram1822_leftRows.map Grid.ofRows
private theorem box27686_29_gram1822_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1822_run0 0 0 1 10 (102453057852047) false = box27686_29_gram1822_left := by decide +kernel

private def box27686_29_gram1822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1822_run0 0 0 1 10 (102453057852047) true).map Grid.toRows)
private def box27686_29_gram1822_right : Option (Grid 12) := box27686_29_gram1822_rightRows.map Grid.ofRows
private theorem box27686_29_gram1822_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1822_run0 0 0 1 10 (102453057852047) true = box27686_29_gram1822_right := by decide +kernel

private def box27686_29_gram1823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1822_left.bind (run row27686Orientation.signs 32 0x856286718261762186b996b896756175967186717621617597838573827387a19541762161a598a38193a6537653914363525371a94043a75273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram1823_run0 : Option (Grid 12) := box27686_29_gram1823_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1823_run0_eq : (box27686_29_gram1822_left.bind (run row27686Orientation.signs 32 0x856286718261762186b996b896756175967186717621617597838573827387a19541762161a598a38193a6537653914363525371a94043a75273a07375a154a1a471a371)) = box27686_29_gram1823_run0 := by decide +kernel

private def box27686_29_gram1823_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1823_run0.bind (run row27686Orientation.signs 2 0x85628671))).map Grid.toRows)
private def box27686_29_gram1823_run32 : Option (Grid 12) := box27686_29_gram1823_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1823_run32_eq : (box27686_29_gram1823_run0.bind (run row27686Orientation.signs 2 0x85628671)) = box27686_29_gram1823_run32 := by decide +kernel

private theorem box27686_29_gram1823_run : box27686_29_gram1822_left.bind (run row27686Orientation.signs 34 0x856286718261762186b996b896756175967186717621617597838573827387a19541762161a598a38193a6537653914363525371a94043a75273a07375a154a1a471a371) = box27686_29_gram1823_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x856286718261762186b996b896756175967186717621617597838573827387a19541762161a598a38193a6537653914363525371a94043a75273a07375a154a1a471a371 box27686_29_gram1823_run0_eq (box27686_29_gram1823_run32_eq)

def box27686_29_gram1823 : Tree 12 := .close 34 0x856286718261762186b996b896756175967186717621617597838573827387a19541762161a598a38193a6537653914363525371a94043a75273a07375a154a1a471a371
private theorem box27686_29_gram1823_checked : box27686_29_gram1823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1822_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1823_run (by decide +kernel)

private def box27686_29_gram1824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1822_right.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617596718671762196b88675617598a385738273975387a19541854186217621a94061a5849381939783a653765391436352537143a787a38273527375a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram1824_run0 : Option (Grid 12) := box27686_29_gram1824_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1824_run0_eq : (box27686_29_gram1822_right.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617596718671762196b88675617598a385738273975387a19541854186217621a94061a5849381939783a653765391436352537143a787a38273527375a154a1a471a371)) = box27686_29_gram1824_run0 := by decide +kernel

private def box27686_29_gram1824_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1824_run0.bind (run row27686Orientation.signs 7 0x826186b996b898b6967561759671))).map Grid.toRows)
private def box27686_29_gram1824_run32 : Option (Grid 12) := box27686_29_gram1824_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1824_run32_eq : (box27686_29_gram1824_run0.bind (run row27686Orientation.signs 7 0x826186b996b898b6967561759671)) = box27686_29_gram1824_run32 := by decide +kernel

private theorem box27686_29_gram1824_run : box27686_29_gram1822_right.bind (run row27686Orientation.signs 39 0x826186b996b898b69675617596718671762196b88675617598a385738273975387a19541854186217621a94061a5849381939783a653765391436352537143a787a38273527375a154a1a471a371) = box27686_29_gram1824_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x826186b996b898b69675617596718671762196b88675617598a385738273975387a19541854186217621a94061a5849381939783a653765391436352537143a787a38273527375a154a1a471a371 box27686_29_gram1824_run0_eq (box27686_29_gram1824_run32_eq)

def box27686_29_gram1824 : Tree 12 := .close 39 0x826186b996b898b69675617596718671762196b88675617598a385738273975387a19541854186217621a94061a5849381939783a653765391436352537143a787a38273527375a154a1a471a371
private theorem box27686_29_gram1824_checked : box27686_29_gram1824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1822_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1824_run (by decide +kernel)

def box27686_29_gram1822 : Tree 12 := .split 14 0x984084a021738073637284a14031327087a3a073a371537143717031 1 10 (102453057852047) box27686_29_gram1823 box27686_29_gram1824
private theorem box27686_29_gram1822_checked : box27686_29_gram1822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1821_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1822_run box27686_29_gram1822_left_eq box27686_29_gram1822_right_eq box27686_29_gram1823_checked box27686_29_gram1824_checked

private def box27686_29_gram1825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1821_right.bind (run row27686Orientation.signs 16 0x637276536372984084a0217380734031327087a38493a073a371537143717031))).map Grid.toRows)
private def box27686_29_gram1825_run0 : Option (Grid 12) := box27686_29_gram1825_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1825_run0_eq : (box27686_29_gram1821_right.bind (run row27686Orientation.signs 16 0x637276536372984084a0217380734031327087a38493a073a371537143717031)) = box27686_29_gram1825_run0 := by decide +kernel

private theorem box27686_29_gram1825_run : box27686_29_gram1821_right.bind (run row27686Orientation.signs 16 0x637276536372984084a0217380734031327087a38493a073a371537143717031) = box27686_29_gram1825_run0 :=
  box27686_29_gram1825_run0_eq

private def box27686_29_gram1825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1825_run0 0 0 1 10 (102453057852047) false).map Grid.toRows)
private def box27686_29_gram1825_left : Option (Grid 12) := box27686_29_gram1825_leftRows.map Grid.ofRows
private theorem box27686_29_gram1825_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1825_run0 0 0 1 10 (102453057852047) false = box27686_29_gram1825_left := by decide +kernel

private def box27686_29_gram1825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1825_run0 0 0 1 10 (102453057852047) true).map Grid.toRows)
private def box27686_29_gram1825_right : Option (Grid 12) := box27686_29_gram1825_rightRows.map Grid.ofRows
private theorem box27686_29_gram1825_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1825_run0 0 0 1 10 (102453057852047) true = box27686_29_gram1825_right := by decide +kernel

private def box27686_29_gram1826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1825_left.bind (run row27686Orientation.signs 32 0x409898b696758671762186b996b89675617596718671762184a06175978387a19541762161a598a38193a6537653914363525371a94043a75273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram1826_run0 : Option (Grid 12) := box27686_29_gram1826_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1826_run0_eq : (box27686_29_gram1825_left.bind (run row27686Orientation.signs 32 0x409898b696758671762186b996b89675617596718671762184a06175978387a19541762161a598a38193a6537653914363525371a94043a75273a07375a154a1a471a371)) = box27686_29_gram1826_run0 := by decide +kernel

private def box27686_29_gram1826_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1826_run0.bind (run row27686Orientation.signs 2 0x409898b6))).map Grid.toRows)
private def box27686_29_gram1826_run32 : Option (Grid 12) := box27686_29_gram1826_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1826_run32_eq : (box27686_29_gram1826_run0.bind (run row27686Orientation.signs 2 0x409898b6)) = box27686_29_gram1826_run32 := by decide +kernel

private theorem box27686_29_gram1826_run : box27686_29_gram1825_left.bind (run row27686Orientation.signs 34 0x409898b696758671762186b996b89675617596718671762184a06175978387a19541762161a598a38193a6537653914363525371a94043a75273a07375a154a1a471a371) = box27686_29_gram1826_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x409898b696758671762186b996b89675617596718671762184a06175978387a19541762161a598a38193a6537653914363525371a94043a75273a07375a154a1a471a371 box27686_29_gram1826_run0_eq (box27686_29_gram1826_run32_eq)

def box27686_29_gram1826 : Tree 12 := .close 34 0x409898b696758671762186b996b89675617596718671762184a06175978387a19541762161a598a38193a6537653914363525371a94043a75273a07375a154a1a471a371
private theorem box27686_29_gram1826_checked : box27686_29_gram1826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1825_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1826_run (by decide +kernel)

private def box27686_29_gram1827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1825_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b896756175978386717621617598a395417621a94061a581938273a653765391436352537187a35273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram1827_run0 : Option (Grid 12) := box27686_29_gram1827_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1827_run0_eq : (box27686_29_gram1825_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b896756175978386717621617598a395417621a94061a581938273a653765391436352537187a35273a07375a154a1a471a371)) = box27686_29_gram1827_run0 := by decide +kernel

private def box27686_29_gram1827_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1827_run0.bind (run row27686Orientation.signs 1 0x6082))).map Grid.toRows)
private def box27686_29_gram1827_run32 : Option (Grid 12) := box27686_29_gram1827_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1827_run32_eq : (box27686_29_gram1827_run0.bind (run row27686Orientation.signs 1 0x6082)) = box27686_29_gram1827_run32 := by decide +kernel

private theorem box27686_29_gram1827_run : box27686_29_gram1825_right.bind (run row27686Orientation.signs 33 0x60828072607276816081826186b996b896756175978386717621617598a395417621a94061a581938273a653765391436352537187a35273a07375a154a1a471a371) = box27686_29_gram1827_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x60828072607276816081826186b996b896756175978386717621617598a395417621a94061a581938273a653765391436352537187a35273a07375a154a1a471a371 box27686_29_gram1827_run0_eq (box27686_29_gram1827_run32_eq)

def box27686_29_gram1827 : Tree 12 := .close 33 0x60828072607276816081826186b996b896756175978386717621617598a395417621a94061a581938273a653765391436352537187a35273a07375a154a1a471a371
private theorem box27686_29_gram1827_checked : box27686_29_gram1827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1825_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1827_run (by decide +kernel)

def box27686_29_gram1825 : Tree 12 := .split 16 0x637276536372984084a0217380734031327087a38493a073a371537143717031 1 10 (102453057852047) box27686_29_gram1826 box27686_29_gram1827
private theorem box27686_29_gram1825_checked : box27686_29_gram1825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1821_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1825_run box27686_29_gram1825_left_eq box27686_29_gram1825_right_eq box27686_29_gram1826_checked box27686_29_gram1827_checked

def box27686_29_gram1821 : Tree 12 := .split 5 0x43a775a1a471a3717651 3 7 (85988642750899) box27686_29_gram1822 box27686_29_gram1825
private theorem box27686_29_gram1821_checked : box27686_29_gram1821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1820_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1821_run box27686_29_gram1821_left_eq box27686_29_gram1821_right_eq box27686_29_gram1822_checked box27686_29_gram1825_checked

private def box27686_29_gram1828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1820_right.bind (run row27686Orientation.signs 4 0x765175a1a4717031))).map Grid.toRows)
private def box27686_29_gram1828_run0 : Option (Grid 12) := box27686_29_gram1828_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1828_run0_eq : (box27686_29_gram1820_right.bind (run row27686Orientation.signs 4 0x765175a1a4717031)) = box27686_29_gram1828_run0 := by decide +kernel

private theorem box27686_29_gram1828_run : box27686_29_gram1820_right.bind (run row27686Orientation.signs 4 0x765175a1a4717031) = box27686_29_gram1828_run0 :=
  box27686_29_gram1828_run0_eq

private def box27686_29_gram1828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1828_run0 0 0 3 7 (85988642750899) false).map Grid.toRows)
private def box27686_29_gram1828_left : Option (Grid 12) := box27686_29_gram1828_leftRows.map Grid.ofRows
private theorem box27686_29_gram1828_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1828_run0 0 0 3 7 (85988642750899) false = box27686_29_gram1828_left := by decide +kernel

private def box27686_29_gram1828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1828_run0 0 0 3 7 (85988642750899) true).map Grid.toRows)
private def box27686_29_gram1828_right : Option (Grid 12) := box27686_29_gram1828_rightRows.map Grid.ofRows
private theorem box27686_29_gram1828_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1828_run0 0 0 3 7 (85988642750899) true = box27686_29_gram1828_right := by decide +kernel

private def box27686_29_gram1829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1828_left.bind (run row27686Orientation.signs 29 0x617576216175817387a176216175817387a1762161a58173a6537653635287a1527381732173914387a15031327043a76372a371537170313270))).map Grid.toRows)
private def box27686_29_gram1829_run0 : Option (Grid 12) := box27686_29_gram1829_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1829_run0_eq : (box27686_29_gram1828_left.bind (run row27686Orientation.signs 29 0x617576216175817387a176216175817387a1762161a58173a6537653635287a1527381732173914387a15031327043a76372a371537170313270)) = box27686_29_gram1829_run0 := by decide +kernel

private theorem box27686_29_gram1829_run : box27686_29_gram1828_left.bind (run row27686Orientation.signs 29 0x617576216175817387a176216175817387a1762161a58173a6537653635287a1527381732173914387a15031327043a76372a371537170313270) = box27686_29_gram1829_run0 :=
  box27686_29_gram1829_run0_eq

private def box27686_29_gram1829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1829_run0 0 0 1 10 (102453057852047) false).map Grid.toRows)
private def box27686_29_gram1829_left : Option (Grid 12) := box27686_29_gram1829_leftRows.map Grid.ofRows
private theorem box27686_29_gram1829_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1829_run0 0 0 1 10 (102453057852047) false = box27686_29_gram1829_left := by decide +kernel

private def box27686_29_gram1829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1829_run0 0 0 1 10 (102453057852047) true).map Grid.toRows)
private def box27686_29_gram1829_right : Option (Grid 12) := box27686_29_gram1829_rightRows.map Grid.ofRows
private theorem box27686_29_gram1829_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1829_run0 0 0 1 10 (102453057852047) true = box27686_29_gram1829_right := by decide +kernel

private def box27686_29_gram1830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1829_left.bind (run row27686Orientation.signs 32 0x80538562826186b996b898b696718671984096b861759783857382735273817380739753914387a184a186715371405195417621983084a743a7617581738073507387a175a154a1a471a3717621))).map Grid.toRows)
private def box27686_29_gram1830_run0 : Option (Grid 12) := box27686_29_gram1830_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1830_run0_eq : (box27686_29_gram1829_left.bind (run row27686Orientation.signs 32 0x80538562826186b996b898b696718671984096b861759783857382735273817380739753914387a184a186715371405195417621983084a743a7617581738073507387a175a154a1a471a3717621)) = box27686_29_gram1830_run0 := by decide +kernel

private def box27686_29_gram1830_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1830_run0.bind (run row27686Orientation.signs 7 0x80538562826186b996b898b69671))).map Grid.toRows)
private def box27686_29_gram1830_run32 : Option (Grid 12) := box27686_29_gram1830_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1830_run32_eq : (box27686_29_gram1830_run0.bind (run row27686Orientation.signs 7 0x80538562826186b996b898b69671)) = box27686_29_gram1830_run32 := by decide +kernel

private theorem box27686_29_gram1830_run : box27686_29_gram1829_left.bind (run row27686Orientation.signs 39 0x80538562826186b996b898b696718671984096b861759783857382735273817380739753914387a184a186715371405195417621983084a743a7617581738073507387a175a154a1a471a3717621) = box27686_29_gram1830_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x80538562826186b996b898b696718671984096b861759783857382735273817380739753914387a184a186715371405195417621983084a743a7617581738073507387a175a154a1a471a3717621 box27686_29_gram1830_run0_eq (box27686_29_gram1830_run32_eq)

def box27686_29_gram1830 : Tree 12 := .close 39 0x80538562826186b996b898b696718671984096b861759783857382735273817380739753914387a184a186715371405195417621983084a743a7617581738073507387a175a154a1a471a3717621
private theorem box27686_29_gram1830_checked : box27686_29_gram1830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1829_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1830_run (by decide +kernel)

private def box27686_29_gram1831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1829_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b661758273807387a1967186717621984096b861759783817380739753914387a184a186715371405195417621983084a743a7617587a381738073507387a175a154a1a471a3717621))).map Grid.toRows)
private def box27686_29_gram1831_run0 : Option (Grid 12) := box27686_29_gram1831_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1831_run0_eq : (box27686_29_gram1829_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b661758273807387a1967186717621984096b861759783817380739753914387a184a186715371405195417621983084a743a7617587a381738073507387a175a154a1a471a3717621)) = box27686_29_gram1831_run0 := by decide +kernel

private def box27686_29_gram1831_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1831_run0.bind (run row27686Orientation.signs 13 0x60828072607276816081826186b996b898b661758273807387a1))).map Grid.toRows)
private def box27686_29_gram1831_run32 : Option (Grid 12) := box27686_29_gram1831_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1831_run32_eq : (box27686_29_gram1831_run0.bind (run row27686Orientation.signs 13 0x60828072607276816081826186b996b898b661758273807387a1)) = box27686_29_gram1831_run32 := by decide +kernel

private theorem box27686_29_gram1831_run : box27686_29_gram1829_right.bind (run row27686Orientation.signs 45 0x60828072607276816081826186b996b898b661758273807387a1967186717621984096b861759783817380739753914387a184a186715371405195417621983084a743a7617587a381738073507387a175a154a1a471a3717621) = box27686_29_gram1831_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x60828072607276816081826186b996b898b661758273807387a1967186717621984096b861759783817380739753914387a184a186715371405195417621983084a743a7617587a381738073507387a175a154a1a471a3717621 box27686_29_gram1831_run0_eq (box27686_29_gram1831_run32_eq)

def box27686_29_gram1831 : Tree 12 := .close 45 0x60828072607276816081826186b996b898b661758273807387a1967186717621984096b861759783817380739753914387a184a186715371405195417621983084a743a7617587a381738073507387a175a154a1a471a3717621
private theorem box27686_29_gram1831_checked : box27686_29_gram1831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1829_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1831_run (by decide +kernel)

def box27686_29_gram1829 : Tree 12 := .split 29 0x617576216175817387a176216175817387a1762161a58173a6537653635287a1527381732173914387a15031327043a76372a371537170313270 1 10 (102453057852047) box27686_29_gram1830 box27686_29_gram1831
private theorem box27686_29_gram1829_checked : box27686_29_gram1829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1828_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1829_run box27686_29_gram1829_left_eq box27686_29_gram1829_right_eq box27686_29_gram1830_checked box27686_29_gram1831_checked

private def box27686_29_gram1832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1828_right.bind (run row27686Orientation.signs 9 0x8173217363723270a07287a1847153717031))).map Grid.toRows)
private def box27686_29_gram1832_run0 : Option (Grid 12) := box27686_29_gram1832_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1832_run0_eq : (box27686_29_gram1828_right.bind (run row27686Orientation.signs 9 0x8173217363723270a07287a1847153717031)) = box27686_29_gram1832_run0 := by decide +kernel

private theorem box27686_29_gram1832_run : box27686_29_gram1828_right.bind (run row27686Orientation.signs 9 0x8173217363723270a07287a1847153717031) = box27686_29_gram1832_run0 :=
  box27686_29_gram1832_run0_eq

private def box27686_29_gram1832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1832_run0 0 0 1 10 (102453057852047) false).map Grid.toRows)
private def box27686_29_gram1832_left : Option (Grid 12) := box27686_29_gram1832_leftRows.map Grid.ofRows
private theorem box27686_29_gram1832_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1832_run0 0 0 1 10 (102453057852047) false = box27686_29_gram1832_left := by decide +kernel

private def box27686_29_gram1832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1832_run0 0 0 1 10 (102453057852047) true).map Grid.toRows)
private def box27686_29_gram1832_right : Option (Grid 12) := box27686_29_gram1832_rightRows.map Grid.ofRows
private theorem box27686_29_gram1832_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1832_run0 0 0 1 10 (102453057852047) true = box27686_29_gram1832_right := by decide +kernel

private def box27686_29_gram1833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1832_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b996b898b66175978387a1967186717621984096b86175978384a1867176219840617581738073975387a184a1405195415031762184a061a581738073a65376539143635287a15371405143a752738173a073507387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_29_gram1833_run0 : Option (Grid 12) := box27686_29_gram1833_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1833_run0_eq : (box27686_29_gram1832_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b996b898b66175978387a1967186717621984096b86175978384a1867176219840617581738073975387a184a1405195415031762184a061a581738073a65376539143635287a15371405143a752738173a073507387a175a154a150a1a471a371)) = box27686_29_gram1833_run0 := by decide +kernel

private def box27686_29_gram1833_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1833_run0.bind (run row27686Orientation.signs 23 0x86b996b898b696718671762186b996b898b66175978387a1967186717621984096b86175978384a1867176219840))).map Grid.toRows)
private def box27686_29_gram1833_run32 : Option (Grid 12) := box27686_29_gram1833_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1833_run32_eq : (box27686_29_gram1833_run0.bind (run row27686Orientation.signs 23 0x86b996b898b696718671762186b996b898b66175978387a1967186717621984096b86175978384a1867176219840)) = box27686_29_gram1833_run32 := by decide +kernel

private theorem box27686_29_gram1833_run : box27686_29_gram1832_left.bind (run row27686Orientation.signs 55 0x86b996b898b696718671762186b996b898b66175978387a1967186717621984096b86175978384a1867176219840617581738073975387a184a1405195415031762184a061a581738073a65376539143635287a15371405143a752738173a073507387a175a154a150a1a471a371) = box27686_29_gram1833_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x86b996b898b696718671762186b996b898b66175978387a1967186717621984096b86175978384a1867176219840617581738073975387a184a1405195415031762184a061a581738073a65376539143635287a15371405143a752738173a073507387a175a154a150a1a471a371 box27686_29_gram1833_run0_eq (box27686_29_gram1833_run32_eq)

def box27686_29_gram1833 : Tree 12 := .close 55 0x86b996b898b696718671762186b996b898b66175978387a1967186717621984096b86175978384a1867176219840617581738073975387a184a1405195415031762184a061a581738073a65376539143635287a15371405143a752738173a073507387a175a154a150a1a471a371
private theorem box27686_29_gram1833_checked : box27686_29_gram1833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1832_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1833_run (by decide +kernel)

private def box27686_29_gram1834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1832_right.bind (run row27686Orientation.signs 32 0x60828072607287a17681608186718261762186b996b898b661758273817387a196718671762196b86175867176219840617581738073975387a184a1405195415031762184a0974061a58173a65376539143635287a15371405143a787a352738173a0738073507387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_29_gram1834_run0 : Option (Grid 12) := box27686_29_gram1834_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1834_run0_eq : (box27686_29_gram1832_right.bind (run row27686Orientation.signs 32 0x60828072607287a17681608186718261762186b996b898b661758273817387a196718671762196b86175867176219840617581738073975387a184a1405195415031762184a0974061a58173a65376539143635287a15371405143a787a352738173a0738073507387a175a154a150a1a471a371)) = box27686_29_gram1834_run0 := by decide +kernel

private def box27686_29_gram1834_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1834_run0.bind (run row27686Orientation.signs 26 0x60828072607287a17681608186718261762186b996b898b661758273817387a196718671762196b8617586717621984061758173))).map Grid.toRows)
private def box27686_29_gram1834_run32 : Option (Grid 12) := box27686_29_gram1834_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1834_run32_eq : (box27686_29_gram1834_run0.bind (run row27686Orientation.signs 26 0x60828072607287a17681608186718261762186b996b898b661758273817387a196718671762196b8617586717621984061758173)) = box27686_29_gram1834_run32 := by decide +kernel

private theorem box27686_29_gram1834_run : box27686_29_gram1832_right.bind (run row27686Orientation.signs 58 0x60828072607287a17681608186718261762186b996b898b661758273817387a196718671762196b86175867176219840617581738073975387a184a1405195415031762184a0974061a58173a65376539143635287a15371405143a787a352738173a0738073507387a175a154a150a1a471a371) = box27686_29_gram1834_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x60828072607287a17681608186718261762186b996b898b661758273817387a196718671762196b86175867176219840617581738073975387a184a1405195415031762184a0974061a58173a65376539143635287a15371405143a787a352738173a0738073507387a175a154a150a1a471a371 box27686_29_gram1834_run0_eq (box27686_29_gram1834_run32_eq)

def box27686_29_gram1834 : Tree 12 := .close 58 0x60828072607287a17681608186718261762186b996b898b661758273817387a196718671762196b86175867176219840617581738073975387a184a1405195415031762184a0974061a58173a65376539143635287a15371405143a787a352738173a0738073507387a175a154a150a1a471a371
private theorem box27686_29_gram1834_checked : box27686_29_gram1834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1832_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1834_run (by decide +kernel)

def box27686_29_gram1832 : Tree 12 := .split 9 0x8173217363723270a07287a1847153717031 1 10 (102453057852047) box27686_29_gram1833 box27686_29_gram1834
private theorem box27686_29_gram1832_checked : box27686_29_gram1832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1828_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1832_run box27686_29_gram1832_left_eq box27686_29_gram1832_right_eq box27686_29_gram1833_checked box27686_29_gram1834_checked

def box27686_29_gram1828 : Tree 12 := .split 4 0x765175a1a4717031 3 7 (85988642750899) box27686_29_gram1829 box27686_29_gram1832
private theorem box27686_29_gram1828_checked : box27686_29_gram1828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1820_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1828_run box27686_29_gram1828_left_eq box27686_29_gram1828_right_eq box27686_29_gram1829_checked box27686_29_gram1832_checked

def box27686_29_gram1820 : Tree 12 := .split 0 0x0 1 7 (-40357871039510) box27686_29_gram1821 box27686_29_gram1828
theorem box27686_29_gram1820_checked : box27686_29_gram1820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1819_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1820_run box27686_29_gram1820_left_eq box27686_29_gram1820_right_eq box27686_29_gram1821_checked box27686_29_gram1828_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
