module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram689_right.bind (run row27686Orientation.signs 7 0x8490983084938173807343717031))).map Grid.toRows)
private def box27686_14_gram711_run0 : Option (Grid 12) := box27686_14_gram711_run0Rows.map Grid.ofRows
private theorem box27686_14_gram711_run0_eq : (box27686_14_gram689_right.bind (run row27686Orientation.signs 7 0x8490983084938173807343717031)) = box27686_14_gram711_run0 := by decide +kernel

private theorem box27686_14_gram711_run : box27686_14_gram689_right.bind (run row27686Orientation.signs 7 0x8490983084938173807343717031) = box27686_14_gram711_run0 :=
  box27686_14_gram711_run0_eq

private def box27686_14_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram711_run0 0 0 1 7 (-44323107843747) false).map Grid.toRows)
private def box27686_14_gram711_left : Option (Grid 12) := box27686_14_gram711_leftRows.map Grid.ofRows
private theorem box27686_14_gram711_left_eq : splitChild? row27686Orientation.signs box27686_14_gram711_run0 0 0 1 7 (-44323107843747) false = box27686_14_gram711_left := by decide +kernel

private def box27686_14_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram711_run0 0 0 1 7 (-44323107843747) true).map Grid.toRows)
private def box27686_14_gram711_right : Option (Grid 12) := box27686_14_gram711_rightRows.map Grid.ofRows
private theorem box27686_14_gram711_right_eq : splitChild? row27686Orientation.signs box27686_14_gram711_run0 0 0 1 7 (-44323107843747) true = box27686_14_gram711_right := by decide +kernel

private def box27686_14_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram711_left.bind (run row27686Orientation.signs 15 0x873171848174817387a184a1a4818490984084a78173807387a1a4717031))).map Grid.toRows)
private def box27686_14_gram712_run0 : Option (Grid 12) := box27686_14_gram712_run0Rows.map Grid.ofRows
private theorem box27686_14_gram712_run0_eq : (box27686_14_gram711_left.bind (run row27686Orientation.signs 15 0x873171848174817387a184a1a4818490984084a78173807387a1a4717031)) = box27686_14_gram712_run0 := by decide +kernel

private theorem box27686_14_gram712_run : box27686_14_gram711_left.bind (run row27686Orientation.signs 15 0x873171848174817387a184a1a4818490984084a78173807387a1a4717031) = box27686_14_gram712_run0 :=
  box27686_14_gram712_run0_eq

def box27686_14_gram712 : Tree 12 := .close 15 0x873171848174817387a184a1a4818490984084a78173807387a1a4717031
private theorem box27686_14_gram712_checked : box27686_14_gram712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram711_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram712_run (by decide +kernel)

private theorem box27686_14_gram713_run : box27686_14_gram711_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram711_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram711_right

private def box27686_14_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram711_right 0 0 1 10 (44323107843746) false).map Grid.toRows)
private def box27686_14_gram713_left : Option (Grid 12) := box27686_14_gram713_leftRows.map Grid.ofRows
private theorem box27686_14_gram713_left_eq : splitChild? row27686Orientation.signs box27686_14_gram711_right 0 0 1 10 (44323107843746) false = box27686_14_gram713_left := by decide +kernel

private def box27686_14_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram711_right 0 0 1 10 (44323107843746) true).map Grid.toRows)
private def box27686_14_gram713_right : Option (Grid 12) := box27686_14_gram713_rightRows.map Grid.ofRows
private theorem box27686_14_gram713_right_eq : splitChild? row27686Orientation.signs box27686_14_gram711_right 0 0 1 10 (44323107843746) true = box27686_14_gram713_right := by decide +kernel

private def box27686_14_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram713_left.bind (run row27686Orientation.signs 3 0x87a175a1a471))).map Grid.toRows)
private def box27686_14_gram714_run0 : Option (Grid 12) := box27686_14_gram714_run0Rows.map Grid.ofRows
private theorem box27686_14_gram714_run0_eq : (box27686_14_gram713_left.bind (run row27686Orientation.signs 3 0x87a175a1a471)) = box27686_14_gram714_run0 := by decide +kernel

private theorem box27686_14_gram714_run : box27686_14_gram713_left.bind (run row27686Orientation.signs 3 0x87a175a1a471) = box27686_14_gram714_run0 :=
  box27686_14_gram714_run0_eq

private def box27686_14_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram714_run0 0 0 3 7 (98866445962621) false).map Grid.toRows)
private def box27686_14_gram714_left : Option (Grid 12) := box27686_14_gram714_leftRows.map Grid.ofRows
private theorem box27686_14_gram714_left_eq : splitChild? row27686Orientation.signs box27686_14_gram714_run0 0 0 3 7 (98866445962621) false = box27686_14_gram714_left := by decide +kernel

private def box27686_14_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram714_run0 0 0 3 7 (98866445962621) true).map Grid.toRows)
private def box27686_14_gram714_right : Option (Grid 12) := box27686_14_gram714_rightRows.map Grid.ofRows
private theorem box27686_14_gram714_right_eq : splitChild? row27686Orientation.signs box27686_14_gram714_run0 0 0 3 7 (98866445962621) true = box27686_14_gram714_right := by decide +kernel

private def box27686_14_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram714_left.bind (run row27686Orientation.signs 17 0x817363723270918384737653637287a1708191803270983081738073765363727031))).map Grid.toRows)
private def box27686_14_gram715_run0 : Option (Grid 12) := box27686_14_gram715_run0Rows.map Grid.ofRows
private theorem box27686_14_gram715_run0_eq : (box27686_14_gram714_left.bind (run row27686Orientation.signs 17 0x817363723270918384737653637287a1708191803270983081738073765363727031)) = box27686_14_gram715_run0 := by decide +kernel

private theorem box27686_14_gram715_run : box27686_14_gram714_left.bind (run row27686Orientation.signs 17 0x817363723270918384737653637287a1708191803270983081738073765363727031) = box27686_14_gram715_run0 :=
  box27686_14_gram715_run0_eq

private def box27686_14_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram715_run0 0 0 1 7 (-32734854658264) false).map Grid.toRows)
private def box27686_14_gram715_left : Option (Grid 12) := box27686_14_gram715_leftRows.map Grid.ofRows
private theorem box27686_14_gram715_left_eq : splitChild? row27686Orientation.signs box27686_14_gram715_run0 0 0 1 7 (-32734854658264) false = box27686_14_gram715_left := by decide +kernel

private def box27686_14_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram715_run0 0 0 1 7 (-32734854658264) true).map Grid.toRows)
private def box27686_14_gram715_right : Option (Grid 12) := box27686_14_gram715_rightRows.map Grid.ofRows
private theorem box27686_14_gram715_right_eq : splitChild? row27686Orientation.signs box27686_14_gram715_run0 0 0 1 7 (-32734854658264) true = box27686_14_gram715_right := by decide +kernel

private def box27686_14_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram715_left.bind (run row27686Orientation.signs 7 0x917497839183817387a198719741))).map Grid.toRows)
private def box27686_14_gram716_run0 : Option (Grid 12) := box27686_14_gram716_run0Rows.map Grid.ofRows
private theorem box27686_14_gram716_run0_eq : (box27686_14_gram715_left.bind (run row27686Orientation.signs 7 0x917497839183817387a198719741)) = box27686_14_gram716_run0 := by decide +kernel

private theorem box27686_14_gram716_run : box27686_14_gram715_left.bind (run row27686Orientation.signs 7 0x917497839183817387a198719741) = box27686_14_gram716_run0 :=
  box27686_14_gram716_run0_eq

def box27686_14_gram716 : Tree 12 := .close 7 0x917497839183817387a198719741
private theorem box27686_14_gram716_checked : box27686_14_gram716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram715_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram716_run (by decide +kernel)

private def box27686_14_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram715_right.bind (run row27686Orientation.signs 32 0x82b6b283b362b281827186402130321063873287218782b6b25376326490864096b863a8b586528664a5b193b1839183857382735273a6534081537185417541849063708640b3a8608764a521738073a653765387a184a14081547153719831849063703270817380737653607287a175a184a14081a471a371537175417031))).map Grid.toRows)
private def box27686_14_gram717_run0 : Option (Grid 12) := box27686_14_gram717_run0Rows.map Grid.ofRows
private theorem box27686_14_gram717_run0_eq : (box27686_14_gram715_right.bind (run row27686Orientation.signs 32 0x82b6b283b362b281827186402130321063873287218782b6b25376326490864096b863a8b586528664a5b193b1839183857382735273a6534081537185417541849063708640b3a8608764a521738073a653765387a184a14081547153719831849063703270817380737653607287a175a184a14081a471a371537175417031)) = box27686_14_gram717_run0 := by decide +kernel

private def box27686_14_gram717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram717_run0.bind (run row27686Orientation.signs 32 0x82b6b283b362b281827186402130321063873287218782b6b25376326490864096b863a8b586528664a5b193b1839183857382735273a6534081537185417541))).map Grid.toRows)
private def box27686_14_gram717_run32 : Option (Grid 12) := box27686_14_gram717_run32Rows.map Grid.ofRows
private theorem box27686_14_gram717_run32_eq : (box27686_14_gram717_run0.bind (run row27686Orientation.signs 32 0x82b6b283b362b281827186402130321063873287218782b6b25376326490864096b863a8b586528664a5b193b1839183857382735273a6534081537185417541)) = box27686_14_gram717_run32 := by decide +kernel

private theorem box27686_14_gram717_run : box27686_14_gram715_right.bind (run row27686Orientation.signs 64 0x82b6b283b362b281827186402130321063873287218782b6b25376326490864096b863a8b586528664a5b193b1839183857382735273a6534081537185417541849063708640b3a8608764a521738073a653765387a184a14081547153719831849063703270817380737653607287a175a184a14081a471a371537175417031) = box27686_14_gram717_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x82b6b283b362b281827186402130321063873287218782b6b25376326490864096b863a8b586528664a5b193b1839183857382735273a6534081537185417541849063708640b3a8608764a521738073a653765387a184a14081547153719831849063703270817380737653607287a175a184a14081a471a371537175417031 box27686_14_gram717_run0_eq (box27686_14_gram717_run32_eq)

def box27686_14_gram717 : Tree 12 := .close 64 0x82b6b283b362b281827186402130321063873287218782b6b25376326490864096b863a8b586528664a5b193b1839183857382735273a6534081537185417541849063708640b3a8608764a521738073a653765387a184a14081547153719831849063703270817380737653607287a175a184a14081a471a371537175417031
private theorem box27686_14_gram717_checked : box27686_14_gram717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram715_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram717_run (by decide +kernel)

def box27686_14_gram715 : Tree 12 := .split 17 0x817363723270918384737653637287a1708191803270983081738073765363727031 1 7 (-32734854658264) box27686_14_gram716 box27686_14_gram717
private theorem box27686_14_gram715_checked : box27686_14_gram715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram714_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram715_run box27686_14_gram715_left_eq box27686_14_gram715_right_eq box27686_14_gram716_checked box27686_14_gram717_checked

private def box27686_14_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram714_right.bind (run row27686Orientation.signs 32 0x6387763263877632637063877632637063b996b8608776326370864063b996b8608764a5a653763263708640608764a5b193b1832173a653763263b996b832708640b39864739831803143906370438764a591837653607287a184a154a1a4817081408184906370817376536372607287a184a17081408198319031803132709183b08381737653637287a184a1708191803270b783847381738073765363729871a37197317031))).map Grid.toRows)
private def box27686_14_gram718_run0 : Option (Grid 12) := box27686_14_gram718_run0Rows.map Grid.ofRows
private theorem box27686_14_gram718_run0_eq : (box27686_14_gram714_right.bind (run row27686Orientation.signs 32 0x6387763263877632637063877632637063b996b8608776326370864063b996b8608764a5a653763263708640608764a5b193b1832173a653763263b996b832708640b39864739831803143906370438764a591837653607287a184a154a1a4817081408184906370817376536372607287a184a17081408198319031803132709183b08381737653637287a184a1708191803270b783847381738073765363729871a37197317031)) = box27686_14_gram718_run0 := by decide +kernel

private def box27686_14_gram718_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram718_run0.bind (run row27686Orientation.signs 32 0x6387763263877632637063877632637063b996b8608776326370864063b996b8608764a5a653763263708640608764a5b193b1832173a653763263b996b832708640b39864739831803143906370438764a591837653607287a184a154a1a4817081408184906370))).map Grid.toRows)
private def box27686_14_gram718_run32 : Option (Grid 12) := box27686_14_gram718_run32Rows.map Grid.ofRows
private theorem box27686_14_gram718_run32_eq : (box27686_14_gram718_run0.bind (run row27686Orientation.signs 32 0x6387763263877632637063877632637063b996b8608776326370864063b996b8608764a5a653763263708640608764a5b193b1832173a653763263b996b832708640b39864739831803143906370438764a591837653607287a184a154a1a4817081408184906370)) = box27686_14_gram718_run32 := by decide +kernel

private def box27686_14_gram718_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram718_run32.bind (run row27686Orientation.signs 20 0x6387763263877632637063877632637063b996b8608776326370864063b996b8608764a5a6537632))).map Grid.toRows)
private def box27686_14_gram718_run64 : Option (Grid 12) := box27686_14_gram718_run64Rows.map Grid.ofRows
private theorem box27686_14_gram718_run64_eq : (box27686_14_gram718_run32.bind (run row27686Orientation.signs 20 0x6387763263877632637063877632637063b996b8608776326370864063b996b8608764a5a6537632)) = box27686_14_gram718_run64 := by decide +kernel

private theorem box27686_14_gram718_run : box27686_14_gram714_right.bind (run row27686Orientation.signs 84 0x6387763263877632637063877632637063b996b8608776326370864063b996b8608764a5a653763263708640608764a5b193b1832173a653763263b996b832708640b39864739831803143906370438764a591837653607287a184a154a1a4817081408184906370817376536372607287a184a17081408198319031803132709183b08381737653637287a184a1708191803270b783847381738073765363729871a37197317031) = box27686_14_gram718_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x6387763263877632637063877632637063b996b8608776326370864063b996b8608764a5a653763263708640608764a5b193b1832173a653763263b996b832708640b39864739831803143906370438764a591837653607287a184a154a1a4817081408184906370817376536372607287a184a17081408198319031803132709183b08381737653637287a184a1708191803270b783847381738073765363729871a37197317031 box27686_14_gram718_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x6387763263877632637063877632637063b996b8608776326370864063b996b8608764a5a653763263708640608764a5b193b1832173a653763263b996b832708640b39864739831803143906370438764a591837653607287a184a154a1a4817081408184906370 box27686_14_gram718_run32_eq (box27686_14_gram718_run64_eq))

private def box27686_14_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram718_run64 0 0 1 7 (-32734854658264) false).map Grid.toRows)
private def box27686_14_gram718_left : Option (Grid 12) := box27686_14_gram718_leftRows.map Grid.ofRows
private theorem box27686_14_gram718_left_eq : splitChild? row27686Orientation.signs box27686_14_gram718_run64 0 0 1 7 (-32734854658264) false = box27686_14_gram718_left := by decide +kernel

private def box27686_14_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram718_run64 0 0 1 7 (-32734854658264) true).map Grid.toRows)
private def box27686_14_gram718_right : Option (Grid 12) := box27686_14_gram718_rightRows.map Grid.ofRows
private theorem box27686_14_gram718_right_eq : splitChild? row27686Orientation.signs box27686_14_gram718_run64 0 0 1 7 (-32734854658264) true = box27686_14_gram718_right := by decide +kernel

private def box27686_14_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram718_left.bind (run row27686Orientation.signs 3 0x817484a1a471))).map Grid.toRows)
private def box27686_14_gram719_run0 : Option (Grid 12) := box27686_14_gram719_run0Rows.map Grid.ofRows
private theorem box27686_14_gram719_run0_eq : (box27686_14_gram718_left.bind (run row27686Orientation.signs 3 0x817484a1a471)) = box27686_14_gram719_run0 := by decide +kernel

private theorem box27686_14_gram719_run : box27686_14_gram718_left.bind (run row27686Orientation.signs 3 0x817484a1a471) = box27686_14_gram719_run0 :=
  box27686_14_gram719_run0_eq

def box27686_14_gram719 : Tree 12 := .close 3 0x817484a1a471
private theorem box27686_14_gram719_checked : box27686_14_gram719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram718_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram719_run (by decide +kernel)

private def box27686_14_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram718_right.bind (run row27686Orientation.signs 26 0x831080b990b881738073b06287a1b2a1ba817081ba719831b197608797839183817380736072763287a1b7817081a27197317031))).map Grid.toRows)
private def box27686_14_gram720_run0 : Option (Grid 12) := box27686_14_gram720_run0Rows.map Grid.ofRows
private theorem box27686_14_gram720_run0_eq : (box27686_14_gram718_right.bind (run row27686Orientation.signs 26 0x831080b990b881738073b06287a1b2a1ba817081ba719831b197608797839183817380736072763287a1b7817081a27197317031)) = box27686_14_gram720_run0 := by decide +kernel

private theorem box27686_14_gram720_run : box27686_14_gram718_right.bind (run row27686Orientation.signs 26 0x831080b990b881738073b06287a1b2a1ba817081ba719831b197608797839183817380736072763287a1b7817081a27197317031) = box27686_14_gram720_run0 :=
  box27686_14_gram720_run0_eq

def box27686_14_gram720 : Tree 12 := .close 26 0x831080b990b881738073b06287a1b2a1ba817081ba719831b197608797839183817380736072763287a1b7817081a27197317031
private theorem box27686_14_gram720_checked : box27686_14_gram720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram718_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram720_run (by decide +kernel)

def box27686_14_gram718 : Tree 12 := .split 84 0x6387763263877632637063877632637063b996b8608776326370864063b996b8608764a5a653763263708640608764a5b193b1832173a653763263b996b832708640b39864739831803143906370438764a591837653607287a184a154a1a4817081408184906370817376536372607287a184a17081408198319031803132709183b08381737653637287a184a1708191803270b783847381738073765363729871a37197317031 1 7 (-32734854658264) box27686_14_gram719 box27686_14_gram720
private theorem box27686_14_gram718_checked : box27686_14_gram718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram714_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram718_run box27686_14_gram718_left_eq box27686_14_gram718_right_eq box27686_14_gram719_checked box27686_14_gram720_checked

def box27686_14_gram714 : Tree 12 := .split 3 0x87a175a1a471 3 7 (98866445962621) box27686_14_gram715 box27686_14_gram718
private theorem box27686_14_gram714_checked : box27686_14_gram714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram713_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram714_run box27686_14_gram714_left_eq box27686_14_gram714_right_eq box27686_14_gram715_checked box27686_14_gram718_checked

private def box27686_14_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram713_right.bind (run row27686Orientation.signs 2 0x857175a1))).map Grid.toRows)
private def box27686_14_gram721_run0 : Option (Grid 12) := box27686_14_gram721_run0Rows.map Grid.ofRows
private theorem box27686_14_gram721_run0_eq : (box27686_14_gram713_right.bind (run row27686Orientation.signs 2 0x857175a1)) = box27686_14_gram721_run0 := by decide +kernel

private theorem box27686_14_gram721_run : box27686_14_gram713_right.bind (run row27686Orientation.signs 2 0x857175a1) = box27686_14_gram721_run0 :=
  box27686_14_gram721_run0_eq

private def box27686_14_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram721_run0 0 0 3 7 (98866445962621) false).map Grid.toRows)
private def box27686_14_gram721_left : Option (Grid 12) := box27686_14_gram721_leftRows.map Grid.ofRows
private theorem box27686_14_gram721_left_eq : splitChild? row27686Orientation.signs box27686_14_gram721_run0 0 0 3 7 (98866445962621) false = box27686_14_gram721_left := by decide +kernel

private def box27686_14_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram721_run0 0 0 3 7 (98866445962621) true).map Grid.toRows)
private def box27686_14_gram721_right : Option (Grid 12) := box27686_14_gram721_rightRows.map Grid.ofRows
private theorem box27686_14_gram721_right_eq : splitChild? row27686Orientation.signs box27686_14_gram721_run0 0 0 3 7 (98866445962621) true = box27686_14_gram721_right := by decide +kernel

private def box27686_14_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram721_left.bind (run row27686Orientation.signs 4 0x9783983080737031))).map Grid.toRows)
private def box27686_14_gram722_run0 : Option (Grid 12) := box27686_14_gram722_run0Rows.map Grid.ofRows
private theorem box27686_14_gram722_run0_eq : (box27686_14_gram721_left.bind (run row27686Orientation.signs 4 0x9783983080737031)) = box27686_14_gram722_run0 := by decide +kernel

private theorem box27686_14_gram722_run : box27686_14_gram721_left.bind (run row27686Orientation.signs 4 0x9783983080737031) = box27686_14_gram722_run0 :=
  box27686_14_gram722_run0_eq

private def box27686_14_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram722_run0 0 0 1 7 (-32734854658264) false).map Grid.toRows)
private def box27686_14_gram722_left : Option (Grid 12) := box27686_14_gram722_leftRows.map Grid.ofRows
private theorem box27686_14_gram722_left_eq : splitChild? row27686Orientation.signs box27686_14_gram722_run0 0 0 1 7 (-32734854658264) false = box27686_14_gram722_left := by decide +kernel

private def box27686_14_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram722_run0 0 0 1 7 (-32734854658264) true).map Grid.toRows)
private def box27686_14_gram722_right : Option (Grid 12) := box27686_14_gram722_rightRows.map Grid.ofRows
private theorem box27686_14_gram722_right_eq : splitChild? row27686Orientation.signs box27686_14_gram722_run0 0 0 1 7 (-32734854658264) true = box27686_14_gram722_right := by decide +kernel

private def box27686_14_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram722_left.bind (run row27686Orientation.signs 24 0x917497839183817387a1879198719741719491748193978391838173984387a184a14371918084a743a79174a471a371))).map Grid.toRows)
private def box27686_14_gram723_run0 : Option (Grid 12) := box27686_14_gram723_run0Rows.map Grid.ofRows
private theorem box27686_14_gram723_run0_eq : (box27686_14_gram722_left.bind (run row27686Orientation.signs 24 0x917497839183817387a1879198719741719491748193978391838173984387a184a14371918084a743a79174a471a371)) = box27686_14_gram723_run0 := by decide +kernel

private theorem box27686_14_gram723_run : box27686_14_gram722_left.bind (run row27686Orientation.signs 24 0x917497839183817387a1879198719741719491748193978391838173984387a184a14371918084a743a79174a471a371) = box27686_14_gram723_run0 :=
  box27686_14_gram723_run0_eq

def box27686_14_gram723 : Tree 12 := .close 24 0x917497839183817387a1879198719741719491748193978391838173984387a184a14371918084a743a79174a471a371
private theorem box27686_14_gram723_checked : box27686_14_gram723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram722_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram723_run (by decide +kernel)

private def box27686_14_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram722_right.bind (run row27686Orientation.signs 15 0x6320847381736072765363724390327087a175a153714371407176517031))).map Grid.toRows)
private def box27686_14_gram724_run0 : Option (Grid 12) := box27686_14_gram724_run0Rows.map Grid.ofRows
private theorem box27686_14_gram724_run0_eq : (box27686_14_gram722_right.bind (run row27686Orientation.signs 15 0x6320847381736072765363724390327087a175a153714371407176517031)) = box27686_14_gram724_run0 := by decide +kernel

private theorem box27686_14_gram724_run : box27686_14_gram722_right.bind (run row27686Orientation.signs 15 0x6320847381736072765363724390327087a175a153714371407176517031) = box27686_14_gram724_run0 :=
  box27686_14_gram724_run0_eq

private def box27686_14_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram724_run0 0 0 1 10 (55911361029229) false).map Grid.toRows)
private def box27686_14_gram724_left : Option (Grid 12) := box27686_14_gram724_leftRows.map Grid.ofRows
private theorem box27686_14_gram724_left_eq : splitChild? row27686Orientation.signs box27686_14_gram724_run0 0 0 1 10 (55911361029229) false = box27686_14_gram724_left := by decide +kernel

private def box27686_14_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram724_run0 0 0 1 10 (55911361029229) true).map Grid.toRows)
private def box27686_14_gram724_right : Option (Grid 12) := box27686_14_gram724_rightRows.map Grid.ofRows
private theorem box27686_14_gram724_right_eq : splitChild? row27686Orientation.signs box27686_14_gram724_run0 0 0 1 10 (55911361029229) true = box27686_14_gram724_right := by decide +kernel

private def box27686_14_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram724_left.bind (run row27686Orientation.signs 32 0x98b69640864096b864876087645376328671647198406387618761756173763287a184a18490439063709840638760877632864063a8a65340816370864064a581738073a653765387a184a1537164518490637061a5a68585738173765387a185a175a154a1a471a371))).map Grid.toRows)
private def box27686_14_gram725_run0 : Option (Grid 12) := box27686_14_gram725_run0Rows.map Grid.ofRows
private theorem box27686_14_gram725_run0_eq : (box27686_14_gram724_left.bind (run row27686Orientation.signs 32 0x98b69640864096b864876087645376328671647198406387618761756173763287a184a18490439063709840638760877632864063a8a65340816370864064a581738073a653765387a184a1537164518490637061a5a68585738173765387a185a175a154a1a471a371)) = box27686_14_gram725_run0 := by decide +kernel

private def box27686_14_gram725_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram725_run0.bind (run row27686Orientation.signs 21 0x98b69640864096b864876087645376328671647198406387618761756173763287a184a1849043906370))).map Grid.toRows)
private def box27686_14_gram725_run32 : Option (Grid 12) := box27686_14_gram725_run32Rows.map Grid.ofRows
private theorem box27686_14_gram725_run32_eq : (box27686_14_gram725_run0.bind (run row27686Orientation.signs 21 0x98b69640864096b864876087645376328671647198406387618761756173763287a184a1849043906370)) = box27686_14_gram725_run32 := by decide +kernel

private theorem box27686_14_gram725_run : box27686_14_gram724_left.bind (run row27686Orientation.signs 53 0x98b69640864096b864876087645376328671647198406387618761756173763287a184a18490439063709840638760877632864063a8a65340816370864064a581738073a653765387a184a1537164518490637061a5a68585738173765387a185a175a154a1a471a371) = box27686_14_gram725_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x98b69640864096b864876087645376328671647198406387618761756173763287a184a18490439063709840638760877632864063a8a65340816370864064a581738073a653765387a184a1537164518490637061a5a68585738173765387a185a175a154a1a471a371 box27686_14_gram725_run0_eq (box27686_14_gram725_run32_eq)

def box27686_14_gram725 : Tree 12 := .close 53 0x98b69640864096b864876087645376328671647198406387618761756173763287a184a18490439063709840638760877632864063a8a65340816370864064a581738073a653765387a184a1537164518490637061a5a68585738173765387a185a175a154a1a471a371
private theorem box27686_14_gram725_checked : box27686_14_gram725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram724_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram725_run (by decide +kernel)

private def box27686_14_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram724_right.bind (run row27686Orientation.signs 26 0x7653637276536372765363727653637284a1408164518173807387a184a154715371849084a7617581738073765387a175a1a471))).map Grid.toRows)
private def box27686_14_gram726_run0 : Option (Grid 12) := box27686_14_gram726_run0Rows.map Grid.ofRows
private theorem box27686_14_gram726_run0_eq : (box27686_14_gram724_right.bind (run row27686Orientation.signs 26 0x7653637276536372765363727653637284a1408164518173807387a184a154715371849084a7617581738073765387a175a1a471)) = box27686_14_gram726_run0 := by decide +kernel

private theorem box27686_14_gram726_run : box27686_14_gram724_right.bind (run row27686Orientation.signs 26 0x7653637276536372765363727653637284a1408164518173807387a184a154715371849084a7617581738073765387a175a1a471) = box27686_14_gram726_run0 :=
  box27686_14_gram726_run0_eq

private def box27686_14_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram726_run0 0 0 3 7 (92883545602738) false).map Grid.toRows)
private def box27686_14_gram726_left : Option (Grid 12) := box27686_14_gram726_leftRows.map Grid.ofRows
private theorem box27686_14_gram726_left_eq : splitChild? row27686Orientation.signs box27686_14_gram726_run0 0 0 3 7 (92883545602738) false = box27686_14_gram726_left := by decide +kernel

private def box27686_14_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram726_run0 0 0 3 7 (92883545602738) true).map Grid.toRows)
private def box27686_14_gram726_right : Option (Grid 12) := box27686_14_gram726_rightRows.map Grid.ofRows
private theorem box27686_14_gram726_right_eq : splitChild? row27686Orientation.signs box27686_14_gram726_run0 0 0 3 7 (92883545602738) true = box27686_14_gram726_right := by decide +kernel

private def box27686_14_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram726_left.bind (run row27686Orientation.signs 32 0x21862185617582658273817385627632867163718261861063876187608752866175826586738573763287a163a8528686a5a68585738273817321738073a653635287a185a1327052738173a371537170313270))).map Grid.toRows)
private def box27686_14_gram727_run0 : Option (Grid 12) := box27686_14_gram727_run0Rows.map Grid.ofRows
private theorem box27686_14_gram727_run0_eq : (box27686_14_gram726_left.bind (run row27686Orientation.signs 32 0x21862185617582658273817385627632867163718261861063876187608752866175826586738573763287a163a8528686a5a68585738273817321738073a653635287a185a1327052738173a371537170313270)) = box27686_14_gram727_run0 := by decide +kernel

private def box27686_14_gram727_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram727_run0.bind (run row27686Orientation.signs 10 0x2186218561758265827381738562763286716371))).map Grid.toRows)
private def box27686_14_gram727_run32 : Option (Grid 12) := box27686_14_gram727_run32Rows.map Grid.ofRows
private theorem box27686_14_gram727_run32_eq : (box27686_14_gram727_run0.bind (run row27686Orientation.signs 10 0x2186218561758265827381738562763286716371)) = box27686_14_gram727_run32 := by decide +kernel

private theorem box27686_14_gram727_run : box27686_14_gram726_left.bind (run row27686Orientation.signs 42 0x21862185617582658273817385627632867163718261861063876187608752866175826586738573763287a163a8528686a5a68585738273817321738073a653635287a185a1327052738173a371537170313270) = box27686_14_gram727_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x21862185617582658273817385627632867163718261861063876187608752866175826586738573763287a163a8528686a5a68585738273817321738073a653635287a185a1327052738173a371537170313270 box27686_14_gram727_run0_eq (box27686_14_gram727_run32_eq)

def box27686_14_gram727 : Tree 12 := .close 42 0x21862185617582658273817385627632867163718261861063876187608752866175826586738573763287a163a8528686a5a68585738273817321738073a653635287a185a1327052738173a371537170313270
private theorem box27686_14_gram727_checked : box27686_14_gram727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram726_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram727_run (by decide +kernel)

private def box27686_14_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram726_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978386736352763287a195416370984096b863a860875286918386738573827381738073a65360726352763287a184a182a140819831849063a8a685918385735273817321738073a653635287a185a184a132709840864064a55273917381738073a6536072a371537170313270))).map Grid.toRows)
private def box27686_14_gram728_run0 : Option (Grid 12) := box27686_14_gram728_run0Rows.map Grid.ofRows
private theorem box27686_14_gram728_run0_eq : (box27686_14_gram726_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978386736352763287a195416370984096b863a860875286918386738573827381738073a65360726352763287a184a182a140819831849063a8a685918385735273817321738073a653635287a185a184a132709840864064a55273917381738073a6536072a371537170313270)) = box27686_14_gram728_run0 := by decide +kernel

private def box27686_14_gram728_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram728_run0.bind (run row27686Orientation.signs 29 0x63b996b8b39898b696756375978386736352763287a195416370984096b863a860875286918386738573827381738073a65360726352763287a1))).map Grid.toRows)
private def box27686_14_gram728_run32 : Option (Grid 12) := box27686_14_gram728_run32Rows.map Grid.ofRows
private theorem box27686_14_gram728_run32_eq : (box27686_14_gram728_run0.bind (run row27686Orientation.signs 29 0x63b996b8b39898b696756375978386736352763287a195416370984096b863a860875286918386738573827381738073a65360726352763287a1)) = box27686_14_gram728_run32 := by decide +kernel

private theorem box27686_14_gram728_run : box27686_14_gram726_right.bind (run row27686Orientation.signs 61 0x63b996b8b39898b696756375978386736352763287a195416370984096b863a860875286918386738573827381738073a65360726352763287a184a182a140819831849063a8a685918385735273817321738073a653635287a185a184a132709840864064a55273917381738073a6536072a371537170313270) = box27686_14_gram728_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x63b996b8b39898b696756375978386736352763287a195416370984096b863a860875286918386738573827381738073a65360726352763287a184a182a140819831849063a8a685918385735273817321738073a653635287a185a184a132709840864064a55273917381738073a6536072a371537170313270 box27686_14_gram728_run0_eq (box27686_14_gram728_run32_eq)

def box27686_14_gram728 : Tree 12 := .close 61 0x63b996b8b39898b696756375978386736352763287a195416370984096b863a860875286918386738573827381738073a65360726352763287a184a182a140819831849063a8a685918385735273817321738073a653635287a185a184a132709840864064a55273917381738073a6536072a371537170313270
private theorem box27686_14_gram728_checked : box27686_14_gram728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram726_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram728_run (by decide +kernel)

def box27686_14_gram726 : Tree 12 := .split 26 0x7653637276536372765363727653637284a1408164518173807387a184a154715371849084a7617581738073765387a175a1a471 3 7 (92883545602738) box27686_14_gram727 box27686_14_gram728
private theorem box27686_14_gram726_checked : box27686_14_gram726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram724_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram726_run box27686_14_gram726_left_eq box27686_14_gram726_right_eq box27686_14_gram727_checked box27686_14_gram728_checked

def box27686_14_gram724 : Tree 12 := .split 15 0x6320847381736072765363724390327087a175a153714371407176517031 1 10 (55911361029229) box27686_14_gram725 box27686_14_gram726
private theorem box27686_14_gram724_checked : box27686_14_gram724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram722_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram724_run box27686_14_gram724_left_eq box27686_14_gram724_right_eq box27686_14_gram725_checked box27686_14_gram726_checked

def box27686_14_gram722 : Tree 12 := .split 4 0x9783983080737031 1 7 (-32734854658264) box27686_14_gram723 box27686_14_gram724
private theorem box27686_14_gram722_checked : box27686_14_gram722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram721_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram722_run box27686_14_gram722_left_eq box27686_14_gram722_right_eq box27686_14_gram723_checked box27686_14_gram724_checked

private def box27686_14_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram721_right.bind (run row27686Orientation.signs 16 0x4081b398b78398319031918384738173807387a1918098309230817380737031))).map Grid.toRows)
private def box27686_14_gram729_run0 : Option (Grid 12) := box27686_14_gram729_run0Rows.map Grid.ofRows
private theorem box27686_14_gram729_run0_eq : (box27686_14_gram721_right.bind (run row27686Orientation.signs 16 0x4081b398b78398319031918384738173807387a1918098309230817380737031)) = box27686_14_gram729_run0 := by decide +kernel

private theorem box27686_14_gram729_run : box27686_14_gram721_right.bind (run row27686Orientation.signs 16 0x4081b398b78398319031918384738173807387a1918098309230817380737031) = box27686_14_gram729_run0 :=
  box27686_14_gram729_run0_eq

private def box27686_14_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram729_run0 0 0 1 7 (-32734854658264) false).map Grid.toRows)
private def box27686_14_gram729_left : Option (Grid 12) := box27686_14_gram729_leftRows.map Grid.ofRows
private theorem box27686_14_gram729_left_eq : splitChild? row27686Orientation.signs box27686_14_gram729_run0 0 0 1 7 (-32734854658264) false = box27686_14_gram729_left := by decide +kernel

private def box27686_14_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram729_run0 0 0 1 7 (-32734854658264) true).map Grid.toRows)
private def box27686_14_gram729_right : Option (Grid 12) := box27686_14_gram729_rightRows.map Grid.ofRows
private theorem box27686_14_gram729_right_eq : splitChild? row27686Orientation.signs box27686_14_gram729_run0 0 0 1 7 (-32734854658264) true = box27686_14_gram729_right := by decide +kernel

private def box27686_14_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram729_left.bind (run row27686Orientation.signs 25 0x908484938073439140819871847143719741903143a79174817497839183817387a184a19871a471a3719741873170318490))).map Grid.toRows)
private def box27686_14_gram730_run0 : Option (Grid 12) := box27686_14_gram730_run0Rows.map Grid.ofRows
private theorem box27686_14_gram730_run0_eq : (box27686_14_gram729_left.bind (run row27686Orientation.signs 25 0x908484938073439140819871847143719741903143a79174817497839183817387a184a19871a471a3719741873170318490)) = box27686_14_gram730_run0 := by decide +kernel

private theorem box27686_14_gram730_run : box27686_14_gram729_left.bind (run row27686Orientation.signs 25 0x908484938073439140819871847143719741903143a79174817497839183817387a184a19871a471a3719741873170318490) = box27686_14_gram730_run0 :=
  box27686_14_gram730_run0_eq

def box27686_14_gram730 : Tree 12 := .close 25 0x908484938073439140819871847143719741903143a79174817497839183817387a184a19871a471a3719741873170318490
private theorem box27686_14_gram730_checked : box27686_14_gram730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram729_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram730_run (by decide +kernel)

private def box27686_14_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram729_right.bind (run row27686Orientation.signs 10 0x21737653637253713270b083607275a176517031))).map Grid.toRows)
private def box27686_14_gram731_run0 : Option (Grid 12) := box27686_14_gram731_run0Rows.map Grid.ofRows
private theorem box27686_14_gram731_run0_eq : (box27686_14_gram729_right.bind (run row27686Orientation.signs 10 0x21737653637253713270b083607275a176517031)) = box27686_14_gram731_run0 := by decide +kernel

private theorem box27686_14_gram731_run : box27686_14_gram729_right.bind (run row27686Orientation.signs 10 0x21737653637253713270b083607275a176517031) = box27686_14_gram731_run0 :=
  box27686_14_gram731_run0_eq

private def box27686_14_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram731_run0 0 0 1 10 (55911361029229) false).map Grid.toRows)
private def box27686_14_gram731_left : Option (Grid 12) := box27686_14_gram731_leftRows.map Grid.ofRows
private theorem box27686_14_gram731_left_eq : splitChild? row27686Orientation.signs box27686_14_gram731_run0 0 0 1 10 (55911361029229) false = box27686_14_gram731_left := by decide +kernel

private def box27686_14_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram731_run0 0 0 1 10 (55911361029229) true).map Grid.toRows)
private def box27686_14_gram731_right : Option (Grid 12) := box27686_14_gram731_rightRows.map Grid.ofRows
private theorem box27686_14_gram731_right_eq : splitChild? row27686Orientation.signs box27686_14_gram731_run0 0 0 1 10 (55911361029229) true = box27686_14_gram731_right := by decide +kernel

private def box27686_14_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram731_left.bind (run row27686Orientation.signs 32 0x90b8b062b281827198312180b1972187608782b69783b183b2537632b7816370327063b996b8b398b5865286b1839183864064a5b19381738073a6537653607287a182a17081408153716451983197318490637061a5a6859183857382735273817380737653637287a185a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_14_gram732_run0 : Option (Grid 12) := box27686_14_gram732_run0Rows.map Grid.ofRows
private theorem box27686_14_gram732_run0_eq : (box27686_14_gram731_left.bind (run row27686Orientation.signs 32 0x90b8b062b281827198312180b1972187608782b69783b183b2537632b7816370327063b996b8b398b5865286b1839183864064a5b19381738073a6537653607287a182a17081408153716451983197318490637061a5a6859183857382735273817380737653637287a185a175a184a154a1a471a371)) = box27686_14_gram732_run0 := by decide +kernel

private def box27686_14_gram732_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram732_run0.bind (run row27686Orientation.signs 27 0x90b8b062b281827198312180b1972187608782b69783b183b2537632b7816370327063b996b8b398b5865286b1839183864064a5b193))).map Grid.toRows)
private def box27686_14_gram732_run32 : Option (Grid 12) := box27686_14_gram732_run32Rows.map Grid.ofRows
private theorem box27686_14_gram732_run32_eq : (box27686_14_gram732_run0.bind (run row27686Orientation.signs 27 0x90b8b062b281827198312180b1972187608782b69783b183b2537632b7816370327063b996b8b398b5865286b1839183864064a5b193)) = box27686_14_gram732_run32 := by decide +kernel

private theorem box27686_14_gram732_run : box27686_14_gram731_left.bind (run row27686Orientation.signs 59 0x90b8b062b281827198312180b1972187608782b69783b183b2537632b7816370327063b996b8b398b5865286b1839183864064a5b19381738073a6537653607287a182a17081408153716451983197318490637061a5a6859183857382735273817380737653637287a185a175a184a154a1a471a371) = box27686_14_gram732_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x90b8b062b281827198312180b1972187608782b69783b183b2537632b7816370327063b996b8b398b5865286b1839183864064a5b19381738073a6537653607287a182a17081408153716451983197318490637061a5a6859183857382735273817380737653637287a185a175a184a154a1a471a371 box27686_14_gram732_run0_eq (box27686_14_gram732_run32_eq)

def box27686_14_gram732 : Tree 12 := .close 59 0x90b8b062b281827198312180b1972187608782b69783b183b2537632b7816370327063b996b8b398b5865286b1839183864064a5b19381738073a6537653607287a182a17081408153716451983197318490637061a5a6859183857382735273817380737653637287a185a175a184a154a1a471a371
private theorem box27686_14_gram732_checked : box27686_14_gram732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram731_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram732_run (by decide +kernel)

private def box27686_14_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram731_right.bind (run row27686Orientation.signs 32 0x7653637076536372b062408164519831849061a5a685a9749783918385737653637287a185a184a1a081547153718173a07380737653637287a175a1a471a271))).map Grid.toRows)
private def box27686_14_gram733_run0 : Option (Grid 12) := box27686_14_gram733_run0Rows.map Grid.ofRows
private theorem box27686_14_gram733_run0_eq : (box27686_14_gram731_right.bind (run row27686Orientation.signs 32 0x7653637076536372b062408164519831849061a5a685a9749783918385737653637287a185a184a1a081547153718173a07380737653637287a175a1a471a271)) = box27686_14_gram733_run0 := by decide +kernel

private theorem box27686_14_gram733_run : box27686_14_gram731_right.bind (run row27686Orientation.signs 32 0x7653637076536372b062408164519831849061a5a685a9749783918385737653637287a185a184a1a081547153718173a07380737653637287a175a1a471a271) = box27686_14_gram733_run0 :=
  box27686_14_gram733_run0_eq

private def box27686_14_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram733_run0 0 0 3 7 (104849346322504) false).map Grid.toRows)
private def box27686_14_gram733_left : Option (Grid 12) := box27686_14_gram733_leftRows.map Grid.ofRows
private theorem box27686_14_gram733_left_eq : splitChild? row27686Orientation.signs box27686_14_gram733_run0 0 0 3 7 (104849346322504) false = box27686_14_gram733_left := by decide +kernel

private def box27686_14_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram733_run0 0 0 3 7 (104849346322504) true).map Grid.toRows)
private def box27686_14_gram733_right : Option (Grid 12) := box27686_14_gram733_rightRows.map Grid.ofRows
private theorem box27686_14_gram733_right_eq : splitChild? row27686Orientation.signs box27686_14_gram733_run0 0 0 3 7 (104849346322504) true = box27686_14_gram733_right := by decide +kernel

private def box27686_14_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram733_left.bind (run row27686Orientation.signs 32 0x80b990b898b6967586738073b06276329541637096b863a8b297608797838673a6536352763287a1b781983192a0b180637060a996b863a8b098b1975286a685a9749783918385738273527381738073a653765387a185a182a1b781a08198319031b180637032708640b09864a5b193a983918381732173a0738073a65376536072a371537170316370))).map Grid.toRows)
private def box27686_14_gram734_run0 : Option (Grid 12) := box27686_14_gram734_run0Rows.map Grid.ofRows
private theorem box27686_14_gram734_run0_eq : (box27686_14_gram733_left.bind (run row27686Orientation.signs 32 0x80b990b898b6967586738073b06276329541637096b863a8b297608797838673a6536352763287a1b781983192a0b180637060a996b863a8b098b1975286a685a9749783918385738273527381738073a653765387a185a182a1b781a08198319031b180637032708640b09864a5b193a983918381732173a0738073a65376536072a371537170316370)) = box27686_14_gram734_run0 := by decide +kernel

private def box27686_14_gram734_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram734_run0.bind (run row27686Orientation.signs 32 0x80b990b898b6967586738073b06276329541637096b863a8b297608797838673a6536352763287a1b781983192a0b180637060a996b863a8b098b1975286a685a9749783918385738273))).map Grid.toRows)
private def box27686_14_gram734_run32 : Option (Grid 12) := box27686_14_gram734_run32Rows.map Grid.ofRows
private theorem box27686_14_gram734_run32_eq : (box27686_14_gram734_run0.bind (run row27686Orientation.signs 32 0x80b990b898b6967586738073b06276329541637096b863a8b297608797838673a6536352763287a1b781983192a0b180637060a996b863a8b098b1975286a685a9749783918385738273)) = box27686_14_gram734_run32 := by decide +kernel

private def box27686_14_gram734_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram734_run32.bind (run row27686Orientation.signs 5 0x80b990b898b696758673))).map Grid.toRows)
private def box27686_14_gram734_run64 : Option (Grid 12) := box27686_14_gram734_run64Rows.map Grid.ofRows
private theorem box27686_14_gram734_run64_eq : (box27686_14_gram734_run32.bind (run row27686Orientation.signs 5 0x80b990b898b696758673)) = box27686_14_gram734_run64 := by decide +kernel

private theorem box27686_14_gram734_run : box27686_14_gram733_left.bind (run row27686Orientation.signs 69 0x80b990b898b6967586738073b06276329541637096b863a8b297608797838673a6536352763287a1b781983192a0b180637060a996b863a8b098b1975286a685a9749783918385738273527381738073a653765387a185a182a1b781a08198319031b180637032708640b09864a5b193a983918381732173a0738073a65376536072a371537170316370) = box27686_14_gram734_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x80b990b898b6967586738073b06276329541637096b863a8b297608797838673a6536352763287a1b781983192a0b180637060a996b863a8b098b1975286a685a9749783918385738273527381738073a653765387a185a182a1b781a08198319031b180637032708640b09864a5b193a983918381732173a0738073a65376536072a371537170316370 box27686_14_gram734_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x80b990b898b6967586738073b06276329541637096b863a8b297608797838673a6536352763287a1b781983192a0b180637060a996b863a8b098b1975286a685a9749783918385738273 box27686_14_gram734_run32_eq (box27686_14_gram734_run64_eq))

def box27686_14_gram734 : Tree 12 := .close 69 0x80b990b898b6967586738073b06276329541637096b863a8b297608797838673a6536352763287a1b781983192a0b180637060a996b863a8b098b1975286a685a9749783918385738273527381738073a653765387a185a182a1b781a08198319031b180637032708640b09864a5b193a983918381732173a0738073a65376536072a371537170316370
private theorem box27686_14_gram734_checked : box27686_14_gram734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram733_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram734_run (by decide +kernel)

private def box27686_14_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram733_right.bind (run row27686Orientation.signs 32 0x32103287218782b6218661a5a68586756175826586737632637086b963b960a996b8b398b2975286a685a97497838573827352737653967287a185a182a1b7819831973192a0b180637032708640b09864a5b193a983918381732173a0738073a653765364536072a971a3716371537143719731703163703270))).map Grid.toRows)
private def box27686_14_gram735_run0 : Option (Grid 12) := box27686_14_gram735_run0Rows.map Grid.ofRows
private theorem box27686_14_gram735_run0_eq : (box27686_14_gram733_right.bind (run row27686Orientation.signs 32 0x32103287218782b6218661a5a68586756175826586737632637086b963b960a996b8b398b2975286a685a97497838573827352737653967287a185a182a1b7819831973192a0b180637032708640b09864a5b193a983918381732173a0738073a653765364536072a971a3716371537143719731703163703270)) = box27686_14_gram735_run0 := by decide +kernel

private def box27686_14_gram735_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram735_run0.bind (run row27686Orientation.signs 29 0x32103287218782b6218661a5a68586756175826586737632637086b963b960a996b8b398b2975286a685a97497838573827352737653967287a1))).map Grid.toRows)
private def box27686_14_gram735_run32 : Option (Grid 12) := box27686_14_gram735_run32Rows.map Grid.ofRows
private theorem box27686_14_gram735_run32_eq : (box27686_14_gram735_run0.bind (run row27686Orientation.signs 29 0x32103287218782b6218661a5a68586756175826586737632637086b963b960a996b8b398b2975286a685a97497838573827352737653967287a1)) = box27686_14_gram735_run32 := by decide +kernel

private theorem box27686_14_gram735_run : box27686_14_gram733_right.bind (run row27686Orientation.signs 61 0x32103287218782b6218661a5a68586756175826586737632637086b963b960a996b8b398b2975286a685a97497838573827352737653967287a185a182a1b7819831973192a0b180637032708640b09864a5b193a983918381732173a0738073a653765364536072a971a3716371537143719731703163703270) = box27686_14_gram735_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x32103287218782b6218661a5a68586756175826586737632637086b963b960a996b8b398b2975286a685a97497838573827352737653967287a185a182a1b7819831973192a0b180637032708640b09864a5b193a983918381732173a0738073a653765364536072a971a3716371537143719731703163703270 box27686_14_gram735_run0_eq (box27686_14_gram735_run32_eq)

def box27686_14_gram735 : Tree 12 := .close 61 0x32103287218782b6218661a5a68586756175826586737632637086b963b960a996b8b398b2975286a685a97497838573827352737653967287a185a182a1b7819831973192a0b180637032708640b09864a5b193a983918381732173a0738073a653765364536072a971a3716371537143719731703163703270
private theorem box27686_14_gram735_checked : box27686_14_gram735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram733_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram735_run (by decide +kernel)

def box27686_14_gram733 : Tree 12 := .split 32 0x7653637076536372b062408164519831849061a5a685a9749783918385737653637287a185a184a1a081547153718173a07380737653637287a175a1a471a271 3 7 (104849346322504) box27686_14_gram734 box27686_14_gram735
private theorem box27686_14_gram733_checked : box27686_14_gram733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram731_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram733_run box27686_14_gram733_left_eq box27686_14_gram733_right_eq box27686_14_gram734_checked box27686_14_gram735_checked

def box27686_14_gram731 : Tree 12 := .split 10 0x21737653637253713270b083607275a176517031 1 10 (55911361029229) box27686_14_gram732 box27686_14_gram733
private theorem box27686_14_gram731_checked : box27686_14_gram731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram729_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram731_run box27686_14_gram731_left_eq box27686_14_gram731_right_eq box27686_14_gram732_checked box27686_14_gram733_checked

def box27686_14_gram729 : Tree 12 := .split 16 0x4081b398b78398319031918384738173807387a1918098309230817380737031 1 7 (-32734854658264) box27686_14_gram730 box27686_14_gram731
private theorem box27686_14_gram729_checked : box27686_14_gram729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram721_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram729_run box27686_14_gram729_left_eq box27686_14_gram729_right_eq box27686_14_gram730_checked box27686_14_gram731_checked

def box27686_14_gram721 : Tree 12 := .split 2 0x857175a1 3 7 (98866445962621) box27686_14_gram722 box27686_14_gram729
private theorem box27686_14_gram721_checked : box27686_14_gram721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram713_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram721_run box27686_14_gram721_left_eq box27686_14_gram721_right_eq box27686_14_gram722_checked box27686_14_gram729_checked

def box27686_14_gram713 : Tree 12 := .split 0 0x0 1 10 (44323107843746) box27686_14_gram714 box27686_14_gram721
private theorem box27686_14_gram713_checked : box27686_14_gram713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram711_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram713_run box27686_14_gram713_left_eq box27686_14_gram713_right_eq box27686_14_gram714_checked box27686_14_gram721_checked

def box27686_14_gram711 : Tree 12 := .split 7 0x8490983084938173807343717031 1 7 (-44323107843747) box27686_14_gram712 box27686_14_gram713
theorem box27686_14_gram711_checked : box27686_14_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram689_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram711_run box27686_14_gram711_left_eq box27686_14_gram711_right_eq box27686_14_gram712_checked box27686_14_gram713_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
