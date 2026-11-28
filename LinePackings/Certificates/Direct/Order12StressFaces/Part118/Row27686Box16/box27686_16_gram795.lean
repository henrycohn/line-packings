module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_16_gram795_run : box27686_16_gram793_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram793_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram793_right

private def box27686_16_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram793_right 0 0 1 10 (45318166141760) false).map Grid.toRows)
private def box27686_16_gram795_left : Option (Grid 12) := box27686_16_gram795_leftRows.map Grid.ofRows
private theorem box27686_16_gram795_left_eq : splitChild? row27686Orientation.signs box27686_16_gram793_right 0 0 1 10 (45318166141760) false = box27686_16_gram795_left := by decide +kernel

private def box27686_16_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram793_right 0 0 1 10 (45318166141760) true).map Grid.toRows)
private def box27686_16_gram795_right : Option (Grid 12) := box27686_16_gram795_rightRows.map Grid.ofRows
private theorem box27686_16_gram795_right_eq : splitChild? row27686Orientation.signs box27686_16_gram793_right 0 0 1 10 (45318166141760) true = box27686_16_gram795_right := by decide +kernel

private def box27686_16_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram795_left.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_16_gram796_run0 : Option (Grid 12) := box27686_16_gram796_run0Rows.map Grid.ofRows
private theorem box27686_16_gram796_run0_eq : (box27686_16_gram795_left.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_16_gram796_run0 := by decide +kernel

private theorem box27686_16_gram796_run : box27686_16_gram795_left.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_16_gram796_run0 :=
  box27686_16_gram796_run0_eq

private def box27686_16_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram796_run0 0 0 3 7 (99490919982621) false).map Grid.toRows)
private def box27686_16_gram796_left : Option (Grid 12) := box27686_16_gram796_leftRows.map Grid.ofRows
private theorem box27686_16_gram796_left_eq : splitChild? row27686Orientation.signs box27686_16_gram796_run0 0 0 3 7 (99490919982621) false = box27686_16_gram796_left := by decide +kernel

private def box27686_16_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram796_run0 0 0 3 7 (99490919982621) true).map Grid.toRows)
private def box27686_16_gram796_right : Option (Grid 12) := box27686_16_gram796_rightRows.map Grid.ofRows
private theorem box27686_16_gram796_right_eq : splitChild? row27686Orientation.signs box27686_16_gram796_run0 0 0 3 7 (99490919982621) true = box27686_16_gram796_right := by decide +kernel

private def box27686_16_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram796_left.bind (run row27686Orientation.signs 15 0x847363729183b08376536372918032709830b3a8817380737653a3717031))).map Grid.toRows)
private def box27686_16_gram797_run0 : Option (Grid 12) := box27686_16_gram797_run0Rows.map Grid.ofRows
private theorem box27686_16_gram797_run0_eq : (box27686_16_gram796_left.bind (run row27686Orientation.signs 15 0x847363729183b08376536372918032709830b3a8817380737653a3717031)) = box27686_16_gram797_run0 := by decide +kernel

private theorem box27686_16_gram797_run : box27686_16_gram796_left.bind (run row27686Orientation.signs 15 0x847363729183b08376536372918032709830b3a8817380737653a3717031) = box27686_16_gram797_run0 :=
  box27686_16_gram797_run0_eq

private def box27686_16_gram797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram797_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram797_left : Option (Grid 12) := box27686_16_gram797_leftRows.map Grid.ofRows
private theorem box27686_16_gram797_left_eq : splitChild? row27686Orientation.signs box27686_16_gram797_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram797_left := by decide +kernel

private def box27686_16_gram797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram797_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram797_right : Option (Grid 12) := box27686_16_gram797_rightRows.map Grid.ofRows
private theorem box27686_16_gram797_right_eq : splitChild? row27686Orientation.signs box27686_16_gram797_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram797_right := by decide +kernel

private def box27686_16_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram797_left.bind (run row27686Orientation.signs 9 0x98719741917497839183817387a198719741))).map Grid.toRows)
private def box27686_16_gram798_run0 : Option (Grid 12) := box27686_16_gram798_run0Rows.map Grid.ofRows
private theorem box27686_16_gram798_run0_eq : (box27686_16_gram797_left.bind (run row27686Orientation.signs 9 0x98719741917497839183817387a198719741)) = box27686_16_gram798_run0 := by decide +kernel

private theorem box27686_16_gram798_run : box27686_16_gram797_left.bind (run row27686Orientation.signs 9 0x98719741917497839183817387a198719741) = box27686_16_gram798_run0 :=
  box27686_16_gram798_run0_eq

def box27686_16_gram798 : Tree 12 := .close 9 0x98719741917497839183817387a198719741
private theorem box27686_16_gram798_checked : box27686_16_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram797_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram798_run (by decide +kernel)

private def box27686_16_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram797_right.bind (run row27686Orientation.signs 32 0x918398b0b062b0986087b25376326387b5865286763298316370864063a8608764a5a65376534081a6715371854163708640608764a5857382736173a653765384a140815471849063703270b3a85273817380737653607287a175a184a14081a471a3715371754170318490))).map Grid.toRows)
private def box27686_16_gram799_run0 : Option (Grid 12) := box27686_16_gram799_run0Rows.map Grid.ofRows
private theorem box27686_16_gram799_run0_eq : (box27686_16_gram797_right.bind (run row27686Orientation.signs 32 0x918398b0b062b0986087b25376326387b5865286763298316370864063a8608764a5a65376534081a6715371854163708640608764a5857382736173a653765384a140815471849063703270b3a85273817380737653607287a175a184a14081a471a3715371754170318490)) = box27686_16_gram799_run0 := by decide +kernel

private def box27686_16_gram799_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram799_run0.bind (run row27686Orientation.signs 22 0x918398b0b062b0986087b25376326387b5865286763298316370864063a8608764a5a65376534081a6715371))).map Grid.toRows)
private def box27686_16_gram799_run32 : Option (Grid 12) := box27686_16_gram799_run32Rows.map Grid.ofRows
private theorem box27686_16_gram799_run32_eq : (box27686_16_gram799_run0.bind (run row27686Orientation.signs 22 0x918398b0b062b0986087b25376326387b5865286763298316370864063a8608764a5a65376534081a6715371)) = box27686_16_gram799_run32 := by decide +kernel

private theorem box27686_16_gram799_run : box27686_16_gram797_right.bind (run row27686Orientation.signs 54 0x918398b0b062b0986087b25376326387b5865286763298316370864063a8608764a5a65376534081a6715371854163708640608764a5857382736173a653765384a140815471849063703270b3a85273817380737653607287a175a184a14081a471a3715371754170318490) = box27686_16_gram799_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x918398b0b062b0986087b25376326387b5865286763298316370864063a8608764a5a65376534081a6715371854163708640608764a5857382736173a653765384a140815471849063703270b3a85273817380737653607287a175a184a14081a471a3715371754170318490 box27686_16_gram799_run0_eq (box27686_16_gram799_run32_eq)

def box27686_16_gram799 : Tree 12 := .close 54 0x918398b0b062b0986087b25376326387b5865286763298316370864063a8608764a5a65376534081a6715371854163708640608764a5857382736173a653765384a140815471849063703270b3a85273817380737653607287a175a184a14081a471a3715371754170318490
private theorem box27686_16_gram799_checked : box27686_16_gram799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram797_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram799_run (by decide +kernel)

def box27686_16_gram797 : Tree 12 := .split 15 0x847363729183b08376536372918032709830b3a8817380737653a3717031 1 7 (-33774600269927) box27686_16_gram798 box27686_16_gram799
private theorem box27686_16_gram797_checked : box27686_16_gram797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram796_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram797_run box27686_16_gram797_left_eq box27686_16_gram797_right_eq box27686_16_gram798_checked box27686_16_gram799_checked

private def box27686_16_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram796_right.bind (run row27686Orientation.signs 32 0x76536370b193b1832173765384906370b3987653637260727081983132709183b08381737653637287a1708132709830b7838173807376539143637243717031))).map Grid.toRows)
private def box27686_16_gram800_run0 : Option (Grid 12) := box27686_16_gram800_run0Rows.map Grid.ofRows
private theorem box27686_16_gram800_run0_eq : (box27686_16_gram796_right.bind (run row27686Orientation.signs 32 0x76536370b193b1832173765384906370b3987653637260727081983132709183b08381737653637287a1708132709830b7838173807376539143637243717031)) = box27686_16_gram800_run0 := by decide +kernel

private theorem box27686_16_gram800_run : box27686_16_gram796_right.bind (run row27686Orientation.signs 32 0x76536370b193b1832173765384906370b3987653637260727081983132709183b08381737653637287a1708132709830b7838173807376539143637243717031) = box27686_16_gram800_run0 :=
  box27686_16_gram800_run0_eq

private def box27686_16_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram800_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram800_left : Option (Grid 12) := box27686_16_gram800_leftRows.map Grid.ofRows
private theorem box27686_16_gram800_left_eq : splitChild? row27686Orientation.signs box27686_16_gram800_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram800_left := by decide +kernel

private def box27686_16_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram800_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram800_right : Option (Grid 12) := box27686_16_gram800_rightRows.map Grid.ofRows
private theorem box27686_16_gram800_right_eq : splitChild? row27686Orientation.signs box27686_16_gram800_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram800_right := by decide +kernel

private def box27686_16_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram800_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471))).map Grid.toRows)
private def box27686_16_gram801_run0 : Option (Grid 12) := box27686_16_gram801_run0Rows.map Grid.ofRows
private theorem box27686_16_gram801_run0_eq : (box27686_16_gram800_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471)) = box27686_16_gram801_run0 := by decide +kernel

private theorem box27686_16_gram801_run : box27686_16_gram800_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471) = box27686_16_gram801_run0 :=
  box27686_16_gram801_run0_eq

def box27686_16_gram801 : Tree 12 := .close 5 0x8174817387a184a1a471
private theorem box27686_16_gram801_checked : box27686_16_gram801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram800_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram801_run (by decide +kernel)

private def box27686_16_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram800_right.bind (run row27686Orientation.signs 32 0x90b8b062b2a1b1a960b8b09860878073b062b2a1ba817081ba71983190318640b197608764a5a9839783918381738073a6537653607287a175a184a1b7817081a4715471a3715371a2717541973170316370))).map Grid.toRows)
private def box27686_16_gram802_run0 : Option (Grid 12) := box27686_16_gram802_run0Rows.map Grid.ofRows
private theorem box27686_16_gram802_run0_eq : (box27686_16_gram800_right.bind (run row27686Orientation.signs 32 0x90b8b062b2a1b1a960b8b09860878073b062b2a1ba817081ba71983190318640b197608764a5a9839783918381738073a6537653607287a175a184a1b7817081a4715471a3715371a2717541973170316370)) = box27686_16_gram802_run0 := by decide +kernel

private def box27686_16_gram802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram802_run0.bind (run row27686Orientation.signs 9 0x90b8b062b2a1b1a960b8b09860878073b062))).map Grid.toRows)
private def box27686_16_gram802_run32 : Option (Grid 12) := box27686_16_gram802_run32Rows.map Grid.ofRows
private theorem box27686_16_gram802_run32_eq : (box27686_16_gram802_run0.bind (run row27686Orientation.signs 9 0x90b8b062b2a1b1a960b8b09860878073b062)) = box27686_16_gram802_run32 := by decide +kernel

private theorem box27686_16_gram802_run : box27686_16_gram800_right.bind (run row27686Orientation.signs 41 0x90b8b062b2a1b1a960b8b09860878073b062b2a1ba817081ba71983190318640b197608764a5a9839783918381738073a6537653607287a175a184a1b7817081a4715471a3715371a2717541973170316370) = box27686_16_gram802_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x90b8b062b2a1b1a960b8b09860878073b062b2a1ba817081ba71983190318640b197608764a5a9839783918381738073a6537653607287a175a184a1b7817081a4715471a3715371a2717541973170316370 box27686_16_gram802_run0_eq (box27686_16_gram802_run32_eq)

def box27686_16_gram802 : Tree 12 := .close 41 0x90b8b062b2a1b1a960b8b09860878073b062b2a1ba817081ba71983190318640b197608764a5a9839783918381738073a6537653607287a175a184a1b7817081a4715471a3715371a2717541973170316370
private theorem box27686_16_gram802_checked : box27686_16_gram802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram800_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram802_run (by decide +kernel)

def box27686_16_gram800 : Tree 12 := .split 32 0x76536370b193b1832173765384906370b3987653637260727081983132709183b08381737653637287a1708132709830b7838173807376539143637243717031 1 7 (-33774600269927) box27686_16_gram801 box27686_16_gram802
private theorem box27686_16_gram800_checked : box27686_16_gram800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram796_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram800_run box27686_16_gram800_left_eq box27686_16_gram800_right_eq box27686_16_gram801_checked box27686_16_gram802_checked

def box27686_16_gram796 : Tree 12 := .split 2 0x87a175a1 3 7 (99490919982621) box27686_16_gram797 box27686_16_gram800
private theorem box27686_16_gram796_checked : box27686_16_gram796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram795_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram796_run box27686_16_gram796_left_eq box27686_16_gram796_right_eq box27686_16_gram797_checked box27686_16_gram800_checked

private def box27686_16_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram795_right.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_16_gram803_run0 : Option (Grid 12) := box27686_16_gram803_run0Rows.map Grid.ofRows
private theorem box27686_16_gram803_run0_eq : (box27686_16_gram795_right.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_16_gram803_run0 := by decide +kernel

private theorem box27686_16_gram803_run : box27686_16_gram795_right.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_16_gram803_run0 :=
  box27686_16_gram803_run0_eq

private def box27686_16_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram803_run0 0 0 3 7 (99490919982621) false).map Grid.toRows)
private def box27686_16_gram803_left : Option (Grid 12) := box27686_16_gram803_leftRows.map Grid.ofRows
private theorem box27686_16_gram803_left_eq : splitChild? row27686Orientation.signs box27686_16_gram803_run0 0 0 3 7 (99490919982621) false = box27686_16_gram803_left := by decide +kernel

private def box27686_16_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram803_run0 0 0 3 7 (99490919982621) true).map Grid.toRows)
private def box27686_16_gram803_right : Option (Grid 12) := box27686_16_gram803_rightRows.map Grid.ofRows
private theorem box27686_16_gram803_right_eq : splitChild? row27686Orientation.signs box27686_16_gram803_run0 0 0 3 7 (99490919982621) true = box27686_16_gram803_right := by decide +kernel

private def box27686_16_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram803_left.bind (run row27686Orientation.signs 7 0x9783927385713270983080737031))).map Grid.toRows)
private def box27686_16_gram804_run0 : Option (Grid 12) := box27686_16_gram804_run0Rows.map Grid.ofRows
private theorem box27686_16_gram804_run0_eq : (box27686_16_gram803_left.bind (run row27686Orientation.signs 7 0x9783927385713270983080737031)) = box27686_16_gram804_run0 := by decide +kernel

private theorem box27686_16_gram804_run : box27686_16_gram803_left.bind (run row27686Orientation.signs 7 0x9783927385713270983080737031) = box27686_16_gram804_run0 :=
  box27686_16_gram804_run0_eq

private def box27686_16_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram804_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram804_left : Option (Grid 12) := box27686_16_gram804_leftRows.map Grid.ofRows
private theorem box27686_16_gram804_left_eq : splitChild? row27686Orientation.signs box27686_16_gram804_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram804_left := by decide +kernel

private def box27686_16_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram804_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram804_right : Option (Grid 12) := box27686_16_gram804_rightRows.map Grid.ofRows
private theorem box27686_16_gram804_right_eq : splitChild? row27686Orientation.signs box27686_16_gram804_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram804_right := by decide +kernel

private def box27686_16_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram804_left.bind (run row27686Orientation.signs 32 0x874184909840719491748193978391838173807387a17081408198718471974187319031849091748193978391838173807387a184a19871973184a791749173a471))).map Grid.toRows)
private def box27686_16_gram805_run0 : Option (Grid 12) := box27686_16_gram805_run0Rows.map Grid.ofRows
private theorem box27686_16_gram805_run0_eq : (box27686_16_gram804_left.bind (run row27686Orientation.signs 32 0x874184909840719491748193978391838173807387a17081408198718471974187319031849091748193978391838173807387a184a19871973184a791749173a471)) = box27686_16_gram805_run0 := by decide +kernel

private def box27686_16_gram805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram805_run0.bind (run row27686Orientation.signs 1 0x8741))).map Grid.toRows)
private def box27686_16_gram805_run32 : Option (Grid 12) := box27686_16_gram805_run32Rows.map Grid.ofRows
private theorem box27686_16_gram805_run32_eq : (box27686_16_gram805_run0.bind (run row27686Orientation.signs 1 0x8741)) = box27686_16_gram805_run32 := by decide +kernel

private theorem box27686_16_gram805_run : box27686_16_gram804_left.bind (run row27686Orientation.signs 33 0x874184909840719491748193978391838173807387a17081408198718471974187319031849091748193978391838173807387a184a19871973184a791749173a471) = box27686_16_gram805_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x874184909840719491748193978391838173807387a17081408198718471974187319031849091748193978391838173807387a184a19871973184a791749173a471 box27686_16_gram805_run0_eq (box27686_16_gram805_run32_eq)

def box27686_16_gram805 : Tree 12 := .close 33 0x874184909840719491748193978391838173807387a17081408198718471974187319031849091748193978391838173807387a184a19871973184a791749173a471
private theorem box27686_16_gram805_checked : box27686_16_gram805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram804_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram805_run (by decide +kernel)

private def box27686_16_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram804_right.bind (run row27686Orientation.signs 11 0x76536372607232708173765363725371407176517031))).map Grid.toRows)
private def box27686_16_gram806_run0 : Option (Grid 12) := box27686_16_gram806_run0Rows.map Grid.ofRows
private theorem box27686_16_gram806_run0_eq : (box27686_16_gram804_right.bind (run row27686Orientation.signs 11 0x76536372607232708173765363725371407176517031)) = box27686_16_gram806_run0 := by decide +kernel

private theorem box27686_16_gram806_run : box27686_16_gram804_right.bind (run row27686Orientation.signs 11 0x76536372607232708173765363725371407176517031) = box27686_16_gram806_run0 :=
  box27686_16_gram806_run0_eq

private def box27686_16_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram806_run0 0 0 1 10 (56861732013594) false).map Grid.toRows)
private def box27686_16_gram806_left : Option (Grid 12) := box27686_16_gram806_leftRows.map Grid.ofRows
private theorem box27686_16_gram806_left_eq : splitChild? row27686Orientation.signs box27686_16_gram806_run0 0 0 1 10 (56861732013594) false = box27686_16_gram806_left := by decide +kernel

private def box27686_16_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram806_run0 0 0 1 10 (56861732013594) true).map Grid.toRows)
private def box27686_16_gram806_right : Option (Grid 12) := box27686_16_gram806_rightRows.map Grid.ofRows
private theorem box27686_16_gram806_right_eq : splitChild? row27686Orientation.signs box27686_16_gram806_run0 0 0 1 10 (56861732013594) true = box27686_16_gram806_right := by decide +kernel

private def box27686_16_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram806_left.bind (run row27686Orientation.signs 32 0x409898b69640864096b86487608764a57632a671867164716387618761757632638776326370984063876087617376326370864063a8a653763284906370864063a8a6537653408164516370864064a561a5a68585738073a653765387a185a184a15471537164518490637061a5a68585738473817380737653637287a185a175a154a1a471a371))).map Grid.toRows)
private def box27686_16_gram807_run0 : Option (Grid 12) := box27686_16_gram807_run0Rows.map Grid.ofRows
private theorem box27686_16_gram807_run0_eq : (box27686_16_gram806_left.bind (run row27686Orientation.signs 32 0x409898b69640864096b86487608764a57632a671867164716387618761757632638776326370984063876087617376326370864063a8a653763284906370864063a8a6537653408164516370864064a561a5a68585738073a653765387a185a184a15471537164518490637061a5a68585738473817380737653637287a185a175a154a1a471a371)) = box27686_16_gram807_run0 := by decide +kernel

private def box27686_16_gram807_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram807_run0.bind (run row27686Orientation.signs 32 0x409898b69640864096b86487608764a57632a671867164716387618761757632638776326370984063876087617376326370864063a8a653763284906370864063a8a65376534081))).map Grid.toRows)
private def box27686_16_gram807_run32 : Option (Grid 12) := box27686_16_gram807_run32Rows.map Grid.ofRows
private theorem box27686_16_gram807_run32_eq : (box27686_16_gram807_run0.bind (run row27686Orientation.signs 32 0x409898b69640864096b86487608764a57632a671867164716387618761757632638776326370984063876087617376326370864063a8a653763284906370864063a8a65376534081)) = box27686_16_gram807_run32 := by decide +kernel

private def box27686_16_gram807_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram807_run32.bind (run row27686Orientation.signs 4 0x409898b696408640))).map Grid.toRows)
private def box27686_16_gram807_run64 : Option (Grid 12) := box27686_16_gram807_run64Rows.map Grid.ofRows
private theorem box27686_16_gram807_run64_eq : (box27686_16_gram807_run32.bind (run row27686Orientation.signs 4 0x409898b696408640)) = box27686_16_gram807_run64 := by decide +kernel

private theorem box27686_16_gram807_run : box27686_16_gram806_left.bind (run row27686Orientation.signs 68 0x409898b69640864096b86487608764a57632a671867164716387618761757632638776326370984063876087617376326370864063a8a653763284906370864063a8a6537653408164516370864064a561a5a68585738073a653765387a185a184a15471537164518490637061a5a68585738473817380737653637287a185a175a154a1a471a371) = box27686_16_gram807_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x409898b69640864096b86487608764a57632a671867164716387618761757632638776326370984063876087617376326370864063a8a653763284906370864063a8a6537653408164516370864064a561a5a68585738073a653765387a185a184a15471537164518490637061a5a68585738473817380737653637287a185a175a154a1a471a371 box27686_16_gram807_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x409898b69640864096b86487608764a57632a671867164716387618761757632638776326370984063876087617376326370864063a8a653763284906370864063a8a65376534081 box27686_16_gram807_run32_eq (box27686_16_gram807_run64_eq))

def box27686_16_gram807 : Tree 12 := .close 68 0x409898b69640864096b86487608764a57632a671867164716387618761757632638776326370984063876087617376326370864063a8a653763284906370864063a8a6537653408164516370864064a561a5a68585738073a653765387a185a184a15471537164518490637061a5a68585738473817380737653637287a185a175a154a1a471a371
private theorem box27686_16_gram807_checked : box27686_16_gram807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram806_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram807_run (by decide +kernel)

private def box27686_16_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram806_right.bind (run row27686Orientation.signs 20 0x7653637287a184a1408164518490817380737653637284a15471537184a76175978387a175a1a471))).map Grid.toRows)
private def box27686_16_gram808_run0 : Option (Grid 12) := box27686_16_gram808_run0Rows.map Grid.ofRows
private theorem box27686_16_gram808_run0_eq : (box27686_16_gram806_right.bind (run row27686Orientation.signs 20 0x7653637287a184a1408164518490817380737653637284a15471537184a76175978387a175a1a471)) = box27686_16_gram808_run0 := by decide +kernel

private theorem box27686_16_gram808_run : box27686_16_gram806_right.bind (run row27686Orientation.signs 20 0x7653637287a184a1408164518490817380737653637284a15471537184a76175978387a175a1a471) = box27686_16_gram808_run0 :=
  box27686_16_gram808_run0_eq

private def box27686_16_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram808_run0 0 0 3 7 (93522188406797) false).map Grid.toRows)
private def box27686_16_gram808_left : Option (Grid 12) := box27686_16_gram808_leftRows.map Grid.ofRows
private theorem box27686_16_gram808_left_eq : splitChild? row27686Orientation.signs box27686_16_gram808_run0 0 0 3 7 (93522188406797) false = box27686_16_gram808_left := by decide +kernel

private def box27686_16_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram808_run0 0 0 3 7 (93522188406797) true).map Grid.toRows)
private def box27686_16_gram808_right : Option (Grid 12) := box27686_16_gram808_rightRows.map Grid.ofRows
private theorem box27686_16_gram808_right_eq : splitChild? row27686Orientation.signs box27686_16_gram808_run0 0 0 3 7 (93522188406797) true = box27686_16_gram808_right := by decide +kernel

private def box27686_16_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram808_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675978386736352763287a195416370984096b863a860875286a685918386738573827381738073a65360726352763287a185a184a1408176218490984063a861a5a68585735273817321738073a653635287a185a184a140813270864064a55273917381738073a6536072a371537170313270))).map Grid.toRows)
private def box27686_16_gram809_run0 : Option (Grid 12) := box27686_16_gram809_run0Rows.map Grid.ofRows
private theorem box27686_16_gram809_run0_eq : (box27686_16_gram808_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675978386736352763287a195416370984096b863a860875286a685918386738573827381738073a65360726352763287a185a184a1408176218490984063a861a5a68585735273817321738073a653635287a185a184a140813270864064a55273917381738073a6536072a371537170313270)) = box27686_16_gram809_run0 := by decide +kernel

private def box27686_16_gram809_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram809_run0.bind (run row27686Orientation.signs 29 0x86b996b898b69675978386736352763287a195416370984096b863a860875286a685918386738573827381738073a65360726352763287a185a1))).map Grid.toRows)
private def box27686_16_gram809_run32 : Option (Grid 12) := box27686_16_gram809_run32Rows.map Grid.ofRows
private theorem box27686_16_gram809_run32_eq : (box27686_16_gram809_run0.bind (run row27686Orientation.signs 29 0x86b996b898b69675978386736352763287a195416370984096b863a860875286a685918386738573827381738073a65360726352763287a185a1)) = box27686_16_gram809_run32 := by decide +kernel

private theorem box27686_16_gram809_run : box27686_16_gram808_left.bind (run row27686Orientation.signs 61 0x86b996b898b69675978386736352763287a195416370984096b863a860875286a685918386738573827381738073a65360726352763287a185a184a1408176218490984063a861a5a68585735273817321738073a653635287a185a184a140813270864064a55273917381738073a6536072a371537170313270) = box27686_16_gram809_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x86b996b898b69675978386736352763287a195416370984096b863a860875286a685918386738573827381738073a65360726352763287a185a184a1408176218490984063a861a5a68585735273817321738073a653635287a185a184a140813270864064a55273917381738073a6536072a371537170313270 box27686_16_gram809_run0_eq (box27686_16_gram809_run32_eq)

def box27686_16_gram809 : Tree 12 := .close 61 0x86b996b898b69675978386736352763287a195416370984096b863a860875286a685918386738573827381738073a65360726352763287a185a184a1408176218490984063a861a5a68585735273817321738073a653635287a185a184a140813270864064a55273917381738073a6536072a371537170313270
private theorem box27686_16_gram809_checked : box27686_16_gram809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram808_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram809_run (by decide +kernel)

private def box27686_16_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram808_right.bind (run row27686Orientation.signs 32 0x21a992b8b2989187218798b682b6b285967582658673b25392536352763296b863a8b58652868265a97497838673a65376329541983192a0637063a860875286867385738273a6537632637063a87632a081864063a8a685a9748073a6537653635287a185a184a14081a2716451864064a561a5a685918385735273817321738073a65387a185a184a140818490637032709830b3a8a98391738173a07380736072a37153717031))).map Grid.toRows)
private def box27686_16_gram810_run0 : Option (Grid 12) := box27686_16_gram810_run0Rows.map Grid.ofRows
private theorem box27686_16_gram810_run0_eq : (box27686_16_gram808_right.bind (run row27686Orientation.signs 32 0x21a992b8b2989187218798b682b6b285967582658673b25392536352763296b863a8b58652868265a97497838673a65376329541983192a0637063a860875286867385738273a6537632637063a87632a081864063a8a685a9748073a6537653635287a185a184a14081a2716451864064a561a5a685918385735273817321738073a65387a185a184a140818490637032709830b3a8a98391738173a07380736072a37153717031)) = box27686_16_gram810_run0 := by decide +kernel

private def box27686_16_gram810_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram810_run0.bind (run row27686Orientation.signs 32 0x21a992b8b2989187218798b682b6b285967582658673b25392536352763296b863a8b58652868265a97497838673a65376329541983192a0637063a860875286867385738273a6537632637063a87632a081864063a8a685a9748073a6537653635287a185a184a1))).map Grid.toRows)
private def box27686_16_gram810_run32 : Option (Grid 12) := box27686_16_gram810_run32Rows.map Grid.ofRows
private theorem box27686_16_gram810_run32_eq : (box27686_16_gram810_run0.bind (run row27686Orientation.signs 32 0x21a992b8b2989187218798b682b6b285967582658673b25392536352763296b863a8b58652868265a97497838673a65376329541983192a0637063a860875286867385738273a6537632637063a87632a081864063a8a685a9748073a6537653635287a185a184a1)) = box27686_16_gram810_run32 := by decide +kernel

private def box27686_16_gram810_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram810_run32.bind (run row27686Orientation.signs 20 0x21a992b8b2989187218798b682b6b285967582658673b25392536352763296b863a8b58652868265))).map Grid.toRows)
private def box27686_16_gram810_run64 : Option (Grid 12) := box27686_16_gram810_run64Rows.map Grid.ofRows
private theorem box27686_16_gram810_run64_eq : (box27686_16_gram810_run32.bind (run row27686Orientation.signs 20 0x21a992b8b2989187218798b682b6b285967582658673b25392536352763296b863a8b58652868265)) = box27686_16_gram810_run64 := by decide +kernel

private theorem box27686_16_gram810_run : box27686_16_gram808_right.bind (run row27686Orientation.signs 84 0x21a992b8b2989187218798b682b6b285967582658673b25392536352763296b863a8b58652868265a97497838673a65376329541983192a0637063a860875286867385738273a6537632637063a87632a081864063a8a685a9748073a6537653635287a185a184a14081a2716451864064a561a5a685918385735273817321738073a65387a185a184a140818490637032709830b3a8a98391738173a07380736072a37153717031) = box27686_16_gram810_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x21a992b8b2989187218798b682b6b285967582658673b25392536352763296b863a8b58652868265a97497838673a65376329541983192a0637063a860875286867385738273a6537632637063a87632a081864063a8a685a9748073a6537653635287a185a184a14081a2716451864064a561a5a685918385735273817321738073a65387a185a184a140818490637032709830b3a8a98391738173a07380736072a37153717031 box27686_16_gram810_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x21a992b8b2989187218798b682b6b285967582658673b25392536352763296b863a8b58652868265a97497838673a65376329541983192a0637063a860875286867385738273a6537632637063a87632a081864063a8a685a9748073a6537653635287a185a184a1 box27686_16_gram810_run32_eq (box27686_16_gram810_run64_eq))

def box27686_16_gram810 : Tree 12 := .close 84 0x21a992b8b2989187218798b682b6b285967582658673b25392536352763296b863a8b58652868265a97497838673a65376329541983192a0637063a860875286867385738273a6537632637063a87632a081864063a8a685a9748073a6537653635287a185a184a14081a2716451864064a561a5a685918385735273817321738073a65387a185a184a140818490637032709830b3a8a98391738173a07380736072a37153717031
private theorem box27686_16_gram810_checked : box27686_16_gram810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram808_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram810_run (by decide +kernel)

def box27686_16_gram808 : Tree 12 := .split 20 0x7653637287a184a1408164518490817380737653637284a15471537184a76175978387a175a1a471 3 7 (93522188406797) box27686_16_gram809 box27686_16_gram810
private theorem box27686_16_gram808_checked : box27686_16_gram808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram806_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram808_run box27686_16_gram808_left_eq box27686_16_gram808_right_eq box27686_16_gram809_checked box27686_16_gram810_checked

def box27686_16_gram806 : Tree 12 := .split 11 0x76536372607232708173765363725371407176517031 1 10 (56861732013594) box27686_16_gram807 box27686_16_gram808
private theorem box27686_16_gram806_checked : box27686_16_gram806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram804_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram806_run box27686_16_gram806_left_eq box27686_16_gram806_right_eq box27686_16_gram807_checked box27686_16_gram808_checked

def box27686_16_gram804 : Tree 12 := .split 7 0x9783927385713270983080737031 1 7 (-33774600269927) box27686_16_gram805 box27686_16_gram806
private theorem box27686_16_gram804_checked : box27686_16_gram804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram803_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram804_run box27686_16_gram804_left_eq box27686_16_gram804_right_eq box27686_16_gram805_checked box27686_16_gram806_checked

private def box27686_16_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram803_right.bind (run row27686Orientation.signs 13 0xb398b783983191838473927387a1918032709830817380737031))).map Grid.toRows)
private def box27686_16_gram811_run0 : Option (Grid 12) := box27686_16_gram811_run0Rows.map Grid.ofRows
private theorem box27686_16_gram811_run0_eq : (box27686_16_gram803_right.bind (run row27686Orientation.signs 13 0xb398b783983191838473927387a1918032709830817380737031)) = box27686_16_gram811_run0 := by decide +kernel

private theorem box27686_16_gram811_run : box27686_16_gram803_right.bind (run row27686Orientation.signs 13 0xb398b783983191838473927387a1918032709830817380737031) = box27686_16_gram811_run0 :=
  box27686_16_gram811_run0_eq

private def box27686_16_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram811_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram811_left : Option (Grid 12) := box27686_16_gram811_leftRows.map Grid.ofRows
private theorem box27686_16_gram811_left_eq : splitChild? row27686Orientation.signs box27686_16_gram811_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram811_left := by decide +kernel

private def box27686_16_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram811_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram811_right : Option (Grid 12) := box27686_16_gram811_rightRows.map Grid.ofRows
private theorem box27686_16_gram811_right_eq : splitChild? row27686Orientation.signs box27686_16_gram811_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram811_right := by decide +kernel

private def box27686_16_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram811_left.bind (run row27686Orientation.signs 17 0x809440818471903184909174978391838173807387a184a19871a471974187317031))).map Grid.toRows)
private def box27686_16_gram812_run0 : Option (Grid 12) := box27686_16_gram812_run0Rows.map Grid.ofRows
private theorem box27686_16_gram812_run0_eq : (box27686_16_gram811_left.bind (run row27686Orientation.signs 17 0x809440818471903184909174978391838173807387a184a19871a471974187317031)) = box27686_16_gram812_run0 := by decide +kernel

private theorem box27686_16_gram812_run : box27686_16_gram811_left.bind (run row27686Orientation.signs 17 0x809440818471903184909174978391838173807387a184a19871a471974187317031) = box27686_16_gram812_run0 :=
  box27686_16_gram812_run0_eq

def box27686_16_gram812 : Tree 12 := .close 17 0x809440818471903184909174978391838173807387a184a19871a471974187317031
private theorem box27686_16_gram812_checked : box27686_16_gram812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram811_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram812_run (by decide +kernel)

private def box27686_16_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram811_right.bind (run row27686Orientation.signs 13 0x7653637276536372217353713270b0838073607275a176517031))).map Grid.toRows)
private def box27686_16_gram813_run0 : Option (Grid 12) := box27686_16_gram813_run0Rows.map Grid.ofRows
private theorem box27686_16_gram813_run0_eq : (box27686_16_gram811_right.bind (run row27686Orientation.signs 13 0x7653637276536372217353713270b0838073607275a176517031)) = box27686_16_gram813_run0 := by decide +kernel

private theorem box27686_16_gram813_run : box27686_16_gram811_right.bind (run row27686Orientation.signs 13 0x7653637276536372217353713270b0838073607275a176517031) = box27686_16_gram813_run0 :=
  box27686_16_gram813_run0_eq

private def box27686_16_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram813_run0 0 0 1 10 (56861732013594) false).map Grid.toRows)
private def box27686_16_gram813_left : Option (Grid 12) := box27686_16_gram813_leftRows.map Grid.ofRows
private theorem box27686_16_gram813_left_eq : splitChild? row27686Orientation.signs box27686_16_gram813_run0 0 0 1 10 (56861732013594) false = box27686_16_gram813_left := by decide +kernel

private def box27686_16_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram813_run0 0 0 1 10 (56861732013594) true).map Grid.toRows)
private def box27686_16_gram813_right : Option (Grid 12) := box27686_16_gram813_rightRows.map Grid.ofRows
private theorem box27686_16_gram813_right_eq : splitChild? row27686Orientation.signs box27686_16_gram813_run0 0 0 1 10 (56861732013594) true = box27686_16_gram813_right := by decide +kernel

private def box27686_16_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram813_left.bind (run row27686Orientation.signs 32 0x90b8b062b281b190218060b882b6b0628640b098b2976087925360727632b781708140816451954198319731903192a08490637063a8b197528664a561a5a685a9749783b18391838273527381738073a653765387a185a184a182a1b781a081b180637032708640b398b09864a5857381738073a6537653607287a170814081547153716451983197319031849063706175b193a98391838173a07380737653637287a175a184a154a1a471a371a271))).map Grid.toRows)
private def box27686_16_gram814_run0 : Option (Grid 12) := box27686_16_gram814_run0Rows.map Grid.ofRows
private theorem box27686_16_gram814_run0_eq : (box27686_16_gram813_left.bind (run row27686Orientation.signs 32 0x90b8b062b281b190218060b882b6b0628640b098b2976087925360727632b781708140816451954198319731903192a08490637063a8b197528664a561a5a685a9749783b18391838273527381738073a653765387a185a184a182a1b781a081b180637032708640b398b09864a5857381738073a6537653607287a170814081547153716451983197319031849063706175b193a98391838173a07380737653637287a175a184a154a1a471a371a271)) = box27686_16_gram814_run0 := by decide +kernel

private def box27686_16_gram814_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram814_run0.bind (run row27686Orientation.signs 32 0x90b8b062b281b190218060b882b6b0628640b098b2976087925360727632b781708140816451954198319731903192a08490637063a8b197528664a561a5a685a9749783b18391838273527381738073a653765387a185a184a182a1b781a081b180637032708640b398b09864a58573))).map Grid.toRows)
private def box27686_16_gram814_run32 : Option (Grid 12) := box27686_16_gram814_run32Rows.map Grid.ofRows
private theorem box27686_16_gram814_run32_eq : (box27686_16_gram814_run0.bind (run row27686Orientation.signs 32 0x90b8b062b281b190218060b882b6b0628640b098b2976087925360727632b781708140816451954198319731903192a08490637063a8b197528664a561a5a685a9749783b18391838273527381738073a653765387a185a184a182a1b781a081b180637032708640b398b09864a58573)) = box27686_16_gram814_run32 := by decide +kernel

private def box27686_16_gram814_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram814_run32.bind (run row27686Orientation.signs 24 0x90b8b062b281b190218060b882b6b0628640b098b2976087925360727632b781708140816451954198319731903192a0))).map Grid.toRows)
private def box27686_16_gram814_run64 : Option (Grid 12) := box27686_16_gram814_run64Rows.map Grid.ofRows
private theorem box27686_16_gram814_run64_eq : (box27686_16_gram814_run32.bind (run row27686Orientation.signs 24 0x90b8b062b281b190218060b882b6b0628640b098b2976087925360727632b781708140816451954198319731903192a0)) = box27686_16_gram814_run64 := by decide +kernel

private theorem box27686_16_gram814_run : box27686_16_gram813_left.bind (run row27686Orientation.signs 88 0x90b8b062b281b190218060b882b6b0628640b098b2976087925360727632b781708140816451954198319731903192a08490637063a8b197528664a561a5a685a9749783b18391838273527381738073a653765387a185a184a182a1b781a081b180637032708640b398b09864a5857381738073a6537653607287a170814081547153716451983197319031849063706175b193a98391838173a07380737653637287a175a184a154a1a471a371a271) = box27686_16_gram814_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x90b8b062b281b190218060b882b6b0628640b098b2976087925360727632b781708140816451954198319731903192a08490637063a8b197528664a561a5a685a9749783b18391838273527381738073a653765387a185a184a182a1b781a081b180637032708640b398b09864a5857381738073a6537653607287a170814081547153716451983197319031849063706175b193a98391838173a07380737653637287a175a184a154a1a471a371a271 box27686_16_gram814_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x90b8b062b281b190218060b882b6b0628640b098b2976087925360727632b781708140816451954198319731903192a08490637063a8b197528664a561a5a685a9749783b18391838273527381738073a653765387a185a184a182a1b781a081b180637032708640b398b09864a58573 box27686_16_gram814_run32_eq (box27686_16_gram814_run64_eq))

def box27686_16_gram814 : Tree 12 := .close 88 0x90b8b062b281b190218060b882b6b0628640b098b2976087925360727632b781708140816451954198319731903192a08490637063a8b197528664a561a5a685a9749783b18391838273527381738073a653765387a185a184a182a1b781a081b180637032708640b398b09864a5857381738073a6537653607287a170814081547153716451983197319031849063706175b193a98391838173a07380737653637287a175a184a154a1a471a371a271
private theorem box27686_16_gram814_checked : box27686_16_gram814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram813_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram814_run (by decide +kernel)

private def box27686_16_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram813_right.bind (run row27686Orientation.signs 25 0xa0814081645198319031849080737653637285a184a1547153716175a983918385738173a0737653637287a175a1a471a271))).map Grid.toRows)
private def box27686_16_gram815_run0 : Option (Grid 12) := box27686_16_gram815_run0Rows.map Grid.ofRows
private theorem box27686_16_gram815_run0_eq : (box27686_16_gram813_right.bind (run row27686Orientation.signs 25 0xa0814081645198319031849080737653637285a184a1547153716175a983918385738173a0737653637287a175a1a471a271)) = box27686_16_gram815_run0 := by decide +kernel

private theorem box27686_16_gram815_run : box27686_16_gram813_right.bind (run row27686Orientation.signs 25 0xa0814081645198319031849080737653637285a184a1547153716175a983918385738173a0737653637287a175a1a471a271) = box27686_16_gram815_run0 :=
  box27686_16_gram815_run0_eq

private def box27686_16_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram815_run0 0 0 3 7 (105459651558444) false).map Grid.toRows)
private def box27686_16_gram815_left : Option (Grid 12) := box27686_16_gram815_leftRows.map Grid.ofRows
private theorem box27686_16_gram815_left_eq : splitChild? row27686Orientation.signs box27686_16_gram815_run0 0 0 3 7 (105459651558444) false = box27686_16_gram815_left := by decide +kernel

private def box27686_16_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram815_run0 0 0 3 7 (105459651558444) true).map Grid.toRows)
private def box27686_16_gram815_right : Option (Grid 12) := box27686_16_gram815_rightRows.map Grid.ofRows
private theorem box27686_16_gram815_right_eq : splitChild? row27686Orientation.signs box27686_16_gram815_run0 0 0 3 7 (105459651558444) true = box27686_16_gram815_right := by decide +kernel

private def box27686_16_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram815_left.bind (run row27686Orientation.signs 32 0xb09898b696758673b0627632b281b1802180637096b860b863a882b68673a653b0627632637063a8b297b1976087a6537632b78192a0b1806370864063a8b098b197a685a97497838073a6537653b06287a185a184a1b7814081a27164519541983190318490b180637032708640b09864a561a5a685b193a98391838573827381732173a0738073a65376536072a3715371703163703270))).map Grid.toRows)
private def box27686_16_gram816_run0 : Option (Grid 12) := box27686_16_gram816_run0Rows.map Grid.ofRows
private theorem box27686_16_gram816_run0_eq : (box27686_16_gram815_left.bind (run row27686Orientation.signs 32 0xb09898b696758673b0627632b281b1802180637096b860b863a882b68673a653b0627632637063a8b297b1976087a6537632b78192a0b1806370864063a8b098b197a685a97497838073a6537653b06287a185a184a1b7814081a27164519541983190318490b180637032708640b09864a561a5a685b193a98391838573827381732173a0738073a65376536072a3715371703163703270)) = box27686_16_gram816_run0 := by decide +kernel

private def box27686_16_gram816_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram816_run0.bind (run row27686Orientation.signs 32 0xb09898b696758673b0627632b281b1802180637096b860b863a882b68673a653b0627632637063a8b297b1976087a6537632b78192a0b1806370864063a8b098b197a685a97497838073a6537653b06287a185a184a1b781))).map Grid.toRows)
private def box27686_16_gram816_run32 : Option (Grid 12) := box27686_16_gram816_run32Rows.map Grid.ofRows
private theorem box27686_16_gram816_run32_eq : (box27686_16_gram816_run0.bind (run row27686Orientation.signs 32 0xb09898b696758673b0627632b281b1802180637096b860b863a882b68673a653b0627632637063a8b297b1976087a6537632b78192a0b1806370864063a8b098b197a685a97497838073a6537653b06287a185a184a1b781)) = box27686_16_gram816_run32 := by decide +kernel

private def box27686_16_gram816_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram816_run32.bind (run row27686Orientation.signs 12 0xb09898b696758673b0627632b281b1802180637096b860b8))).map Grid.toRows)
private def box27686_16_gram816_run64 : Option (Grid 12) := box27686_16_gram816_run64Rows.map Grid.ofRows
private theorem box27686_16_gram816_run64_eq : (box27686_16_gram816_run32.bind (run row27686Orientation.signs 12 0xb09898b696758673b0627632b281b1802180637096b860b8)) = box27686_16_gram816_run64 := by decide +kernel

private theorem box27686_16_gram816_run : box27686_16_gram815_left.bind (run row27686Orientation.signs 76 0xb09898b696758673b0627632b281b1802180637096b860b863a882b68673a653b0627632637063a8b297b1976087a6537632b78192a0b1806370864063a8b098b197a685a97497838073a6537653b06287a185a184a1b7814081a27164519541983190318490b180637032708640b09864a561a5a685b193a98391838573827381732173a0738073a65376536072a3715371703163703270) = box27686_16_gram816_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0xb09898b696758673b0627632b281b1802180637096b860b863a882b68673a653b0627632637063a8b297b1976087a6537632b78192a0b1806370864063a8b098b197a685a97497838073a6537653b06287a185a184a1b7814081a27164519541983190318490b180637032708640b09864a561a5a685b193a98391838573827381732173a0738073a65376536072a3715371703163703270 box27686_16_gram816_run0_eq (run_from_eq row27686Orientation.signs 32 12 0xb09898b696758673b0627632b281b1802180637096b860b863a882b68673a653b0627632637063a8b297b1976087a6537632b78192a0b1806370864063a8b098b197a685a97497838073a6537653b06287a185a184a1b781 box27686_16_gram816_run32_eq (box27686_16_gram816_run64_eq))

def box27686_16_gram816 : Tree 12 := .close 76 0xb09898b696758673b0627632b281b1802180637096b860b863a882b68673a653b0627632637063a8b297b1976087a6537632b78192a0b1806370864063a8b098b197a685a97497838073a6537653b06287a185a184a1b7814081a27164519541983190318490b180637032708640b09864a561a5a685b193a98391838573827381732173a0738073a65376536072a3715371703163703270
private theorem box27686_16_gram816_checked : box27686_16_gram816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram815_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram816_run (by decide +kernel)

private def box27686_16_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram815_right.bind (run row27686Orientation.signs 32 0x8760762086b996b8608786739672763287a19831973192a0637086b963b960a996b8b398a68591838573817380737653967287a185a1a971a27198319731903192a021a063703270864064a5a685a98391838173a0738073a653765364536072a971a371637153714371973170316370))).map Grid.toRows)
private def box27686_16_gram817_run0 : Option (Grid 12) := box27686_16_gram817_run0Rows.map Grid.ofRows
private theorem box27686_16_gram817_run0_eq : (box27686_16_gram815_right.bind (run row27686Orientation.signs 32 0x8760762086b996b8608786739672763287a19831973192a0637086b963b960a996b8b398a68591838573817380737653967287a185a1a971a27198319731903192a021a063703270864064a5a685a98391838173a0738073a653765364536072a971a371637153714371973170316370)) = box27686_16_gram817_run0 := by decide +kernel

private def box27686_16_gram817_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram817_run0.bind (run row27686Orientation.signs 24 0x8760762086b996b8608786739672763287a19831973192a0637086b963b960a996b8b398a68591838573817380737653))).map Grid.toRows)
private def box27686_16_gram817_run32 : Option (Grid 12) := box27686_16_gram817_run32Rows.map Grid.ofRows
private theorem box27686_16_gram817_run32_eq : (box27686_16_gram817_run0.bind (run row27686Orientation.signs 24 0x8760762086b996b8608786739672763287a19831973192a0637086b963b960a996b8b398a68591838573817380737653)) = box27686_16_gram817_run32 := by decide +kernel

private theorem box27686_16_gram817_run : box27686_16_gram815_right.bind (run row27686Orientation.signs 56 0x8760762086b996b8608786739672763287a19831973192a0637086b963b960a996b8b398a68591838573817380737653967287a185a1a971a27198319731903192a021a063703270864064a5a685a98391838173a0738073a653765364536072a971a371637153714371973170316370) = box27686_16_gram817_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x8760762086b996b8608786739672763287a19831973192a0637086b963b960a996b8b398a68591838573817380737653967287a185a1a971a27198319731903192a021a063703270864064a5a685a98391838173a0738073a653765364536072a971a371637153714371973170316370 box27686_16_gram817_run0_eq (box27686_16_gram817_run32_eq)

def box27686_16_gram817 : Tree 12 := .close 56 0x8760762086b996b8608786739672763287a19831973192a0637086b963b960a996b8b398a68591838573817380737653967287a185a1a971a27198319731903192a021a063703270864064a5a685a98391838173a0738073a653765364536072a971a371637153714371973170316370
private theorem box27686_16_gram817_checked : box27686_16_gram817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram815_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram817_run (by decide +kernel)

def box27686_16_gram815 : Tree 12 := .split 25 0xa0814081645198319031849080737653637285a184a1547153716175a983918385738173a0737653637287a175a1a471a271 3 7 (105459651558444) box27686_16_gram816 box27686_16_gram817
private theorem box27686_16_gram815_checked : box27686_16_gram815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram813_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram815_run box27686_16_gram815_left_eq box27686_16_gram815_right_eq box27686_16_gram816_checked box27686_16_gram817_checked

def box27686_16_gram813 : Tree 12 := .split 13 0x7653637276536372217353713270b0838073607275a176517031 1 10 (56861732013594) box27686_16_gram814 box27686_16_gram815
private theorem box27686_16_gram813_checked : box27686_16_gram813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram811_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram813_run box27686_16_gram813_left_eq box27686_16_gram813_right_eq box27686_16_gram814_checked box27686_16_gram815_checked

def box27686_16_gram811 : Tree 12 := .split 13 0xb398b783983191838473927387a1918032709830817380737031 1 7 (-33774600269927) box27686_16_gram812 box27686_16_gram813
private theorem box27686_16_gram811_checked : box27686_16_gram811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram803_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram811_run box27686_16_gram811_left_eq box27686_16_gram811_right_eq box27686_16_gram812_checked box27686_16_gram813_checked

def box27686_16_gram803 : Tree 12 := .split 2 0x87a175a1 3 7 (99490919982621) box27686_16_gram804 box27686_16_gram811
private theorem box27686_16_gram803_checked : box27686_16_gram803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram795_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram803_run box27686_16_gram803_left_eq box27686_16_gram803_right_eq box27686_16_gram804_checked box27686_16_gram811_checked

def box27686_16_gram795 : Tree 12 := .split 0 0x0 1 10 (45318166141760) box27686_16_gram796 box27686_16_gram803
theorem box27686_16_gram795_checked : box27686_16_gram795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram793_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram795_run box27686_16_gram795_left_eq box27686_16_gram795_right_eq box27686_16_gram796_checked box27686_16_gram803_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
