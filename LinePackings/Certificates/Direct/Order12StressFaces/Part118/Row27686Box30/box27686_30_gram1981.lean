module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram1981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1977_right.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
private def box27686_30_gram1981_run0 : Option (Grid 12) := box27686_30_gram1981_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1981_run0_eq : (box27686_30_gram1977_right.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_30_gram1981_run0 := by decide +kernel

private theorem box27686_30_gram1981_run : box27686_30_gram1977_right.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_30_gram1981_run0 :=
  box27686_30_gram1981_run0_eq

private def box27686_30_gram1981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1981_run0 0 0 3 7 (98063949202180) false).map Grid.toRows)
private def box27686_30_gram1981_left : Option (Grid 12) := box27686_30_gram1981_leftRows.map Grid.ofRows
private theorem box27686_30_gram1981_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1981_run0 0 0 3 7 (98063949202180) false = box27686_30_gram1981_left := by decide +kernel

private def box27686_30_gram1981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1981_run0 0 0 3 7 (98063949202180) true).map Grid.toRows)
private def box27686_30_gram1981_right : Option (Grid 12) := box27686_30_gram1981_rightRows.map Grid.ofRows
private theorem box27686_30_gram1981_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1981_run0 0 0 3 7 (98063949202180) true = box27686_30_gram1981_right := by decide +kernel

private def box27686_30_gram1982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1981_left.bind (run row27686Orientation.signs 8 0x63722173765363723270607253717031))).map Grid.toRows)
private def box27686_30_gram1982_run0 : Option (Grid 12) := box27686_30_gram1982_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1982_run0_eq : (box27686_30_gram1981_left.bind (run row27686Orientation.signs 8 0x63722173765363723270607253717031)) = box27686_30_gram1982_run0 := by decide +kernel

private theorem box27686_30_gram1982_run : box27686_30_gram1981_left.bind (run row27686Orientation.signs 8 0x63722173765363723270607253717031) = box27686_30_gram1982_run0 :=
  box27686_30_gram1982_run0_eq

private def box27686_30_gram1982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1982_run0 0 0 1 10 (80399494131143) false).map Grid.toRows)
private def box27686_30_gram1982_left : Option (Grid 12) := box27686_30_gram1982_leftRows.map Grid.ofRows
private theorem box27686_30_gram1982_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1982_run0 0 0 1 10 (80399494131143) false = box27686_30_gram1982_left := by decide +kernel

private def box27686_30_gram1982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1982_run0 0 0 1 10 (80399494131143) true).map Grid.toRows)
private def box27686_30_gram1982_right : Option (Grid 12) := box27686_30_gram1982_rightRows.map Grid.ofRows
private theorem box27686_30_gram1982_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1982_run0 0 0 1 10 (80399494131143) true = box27686_30_gram1982_right := by decide +kernel

private def box27686_30_gram1983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1982_left.bind (run row27686Orientation.signs 26 0x61a5817387a16370817380736073a653763287a1637081736073763287a163707632637143a761758173765387a175a1a471a371))).map Grid.toRows)
private def box27686_30_gram1983_run0 : Option (Grid 12) := box27686_30_gram1983_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1983_run0_eq : (box27686_30_gram1982_left.bind (run row27686Orientation.signs 26 0x61a5817387a16370817380736073a653763287a1637081736073763287a163707632637143a761758173765387a175a1a471a371)) = box27686_30_gram1983_run0 := by decide +kernel

private theorem box27686_30_gram1983_run : box27686_30_gram1982_left.bind (run row27686Orientation.signs 26 0x61a5817387a16370817380736073a653763287a1637081736073763287a163707632637143a761758173765387a175a1a471a371) = box27686_30_gram1983_run0 :=
  box27686_30_gram1983_run0_eq

private def box27686_30_gram1983_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1983_run0 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram1983_left : Option (Grid 12) := box27686_30_gram1983_leftRows.map Grid.ofRows
private theorem box27686_30_gram1983_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1983_run0 0 0 1 7 (-35352679045231) false = box27686_30_gram1983_left := by decide +kernel

private def box27686_30_gram1983_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1983_run0 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram1983_right : Option (Grid 12) := box27686_30_gram1983_rightRows.map Grid.ofRows
private theorem box27686_30_gram1983_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1983_run0 0 0 1 7 (-35352679045231) true = box27686_30_gram1983_right := by decide +kernel

private def box27686_30_gram1984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1983_left.bind (run row27686Orientation.signs 32 0x6490648086b996b864a59675608484939783867380739753a65364539843904387a184a164715471637153714371405195415031762184a021a08490637043a7617591749783a2738173a0736073507391436072763287a175a154a1a4715471a37163715371437170319830))).map Grid.toRows)
private def box27686_30_gram1984_run0 : Option (Grid 12) := box27686_30_gram1984_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1984_run0_eq : (box27686_30_gram1983_left.bind (run row27686Orientation.signs 32 0x6490648086b996b864a59675608484939783867380739753a65364539843904387a184a164715471637153714371405195415031762184a021a08490637043a7617591749783a2738173a0736073507391436072763287a175a154a1a4715471a37163715371437170319830)) = box27686_30_gram1984_run0 := by decide +kernel

private def box27686_30_gram1984_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1984_run0.bind (run row27686Orientation.signs 22 0x6490648086b996b864a59675608484939783867380739753a65364539843904387a184a16471547163715371))).map Grid.toRows)
private def box27686_30_gram1984_run32 : Option (Grid 12) := box27686_30_gram1984_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1984_run32_eq : (box27686_30_gram1984_run0.bind (run row27686Orientation.signs 22 0x6490648086b996b864a59675608484939783867380739753a65364539843904387a184a16471547163715371)) = box27686_30_gram1984_run32 := by decide +kernel

private theorem box27686_30_gram1984_run : box27686_30_gram1983_left.bind (run row27686Orientation.signs 54 0x6490648086b996b864a59675608484939783867380739753a65364539843904387a184a164715471637153714371405195415031762184a021a08490637043a7617591749783a2738173a0736073507391436072763287a175a154a1a4715471a37163715371437170319830) = box27686_30_gram1984_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x6490648086b996b864a59675608484939783867380739753a65364539843904387a184a164715471637153714371405195415031762184a021a08490637043a7617591749783a2738173a0736073507391436072763287a175a154a1a4715471a37163715371437170319830 box27686_30_gram1984_run0_eq (box27686_30_gram1984_run32_eq)

def box27686_30_gram1984 : Tree 12 := .close 54 0x6490648086b996b864a59675608484939783867380739753a65364539843904387a184a164715471637153714371405195415031762184a021a08490637043a7617591749783a2738173a0736073507391436072763287a175a154a1a4715471a37163715371437170319830
private theorem box27686_30_gram1984_checked : box27686_30_gram1984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1983_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1984_run (by decide +kernel)

private def box27686_30_gram1985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1983_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978387a1867195417621983096b861758673817321738073914390436352763287a15471637163703270983043a7617552738173807360736072763287a175a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_30_gram1985_run0 : Option (Grid 12) := box27686_30_gram1985_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1985_run0_eq : (box27686_30_gram1983_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978387a1867195417621983096b861758673817321738073914390436352763287a15471637163703270983043a7617552738173807360736072763287a175a1a471a3716371537143717031)) = box27686_30_gram1985_run0 := by decide +kernel

private def box27686_30_gram1985_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1985_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b696756375978387a18671954176219830))).map Grid.toRows)
private def box27686_30_gram1985_run32 : Option (Grid 12) := box27686_30_gram1985_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1985_run32_eq : (box27686_30_gram1985_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b696756375978387a18671954176219830)) = box27686_30_gram1985_run32 := by decide +kernel

private theorem box27686_30_gram1985_run : box27686_30_gram1983_right.bind (run row27686Orientation.signs 44 0x63b996b8b39898b696756375978387a1867195417621983096b861758673817321738073914390436352763287a15471637163703270983043a7617552738173807360736072763287a175a1a471a3716371537143717031) = box27686_30_gram1985_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b996b8b39898b696756375978387a1867195417621983096b861758673817321738073914390436352763287a15471637163703270983043a7617552738173807360736072763287a175a1a471a3716371537143717031 box27686_30_gram1985_run0_eq (box27686_30_gram1985_run32_eq)

def box27686_30_gram1985 : Tree 12 := .close 44 0x63b996b8b39898b696756375978387a1867195417621983096b861758673817321738073914390436352763287a15471637163703270983043a7617552738173807360736072763287a175a1a471a3716371537143717031
private theorem box27686_30_gram1985_checked : box27686_30_gram1985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1983_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1985_run (by decide +kernel)

def box27686_30_gram1983 : Tree 12 := .split 26 0x61a5817387a16370817380736073a653763287a1637081736073763287a163707632637143a761758173765387a175a1a471a371 1 7 (-35352679045231) box27686_30_gram1984 box27686_30_gram1985
private theorem box27686_30_gram1983_checked : box27686_30_gram1983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1982_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1983_run box27686_30_gram1983_left_eq box27686_30_gram1983_right_eq box27686_30_gram1984_checked box27686_30_gram1985_checked

private def box27686_30_gram1986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1982_right.bind (run row27686Orientation.signs 32 0x96b86175978387a186717621983061758173807387a176216175817387a17621617581737621617587a1762161757621617576216175817387a176216175762161758173763261a5a6539143635287a16371537143a7617552738173765387a175a1a471a371))).map Grid.toRows)
private def box27686_30_gram1986_run0 : Option (Grid 12) := box27686_30_gram1986_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1986_run0_eq : (box27686_30_gram1982_right.bind (run row27686Orientation.signs 32 0x96b86175978387a186717621983061758173807387a176216175817387a17621617581737621617587a1762161757621617576216175817387a176216175762161758173763261a5a6539143635287a16371537143a7617552738173765387a175a1a471a371)) = box27686_30_gram1986_run0 := by decide +kernel

private def box27686_30_gram1986_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1986_run0.bind (run row27686Orientation.signs 19 0x96b86175978387a186717621983061758173807387a176216175817387a17621617581737621))).map Grid.toRows)
private def box27686_30_gram1986_run32 : Option (Grid 12) := box27686_30_gram1986_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1986_run32_eq : (box27686_30_gram1986_run0.bind (run row27686Orientation.signs 19 0x96b86175978387a186717621983061758173807387a176216175817387a17621617581737621)) = box27686_30_gram1986_run32 := by decide +kernel

private theorem box27686_30_gram1986_run : box27686_30_gram1982_right.bind (run row27686Orientation.signs 51 0x96b86175978387a186717621983061758173807387a176216175817387a17621617581737621617587a1762161757621617576216175817387a176216175762161758173763261a5a6539143635287a16371537143a7617552738173765387a175a1a471a371) = box27686_30_gram1986_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x96b86175978387a186717621983061758173807387a176216175817387a17621617581737621617587a1762161757621617576216175817387a176216175762161758173763261a5a6539143635287a16371537143a7617552738173765387a175a1a471a371 box27686_30_gram1986_run0_eq (box27686_30_gram1986_run32_eq)

private def box27686_30_gram1986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1986_run32 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram1986_left : Option (Grid 12) := box27686_30_gram1986_leftRows.map Grid.ofRows
private theorem box27686_30_gram1986_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1986_run32 0 0 1 7 (-35352679045231) false = box27686_30_gram1986_left := by decide +kernel

private def box27686_30_gram1986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1986_run32 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram1986_right : Option (Grid 12) := box27686_30_gram1986_rightRows.map Grid.ofRows
private theorem box27686_30_gram1986_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1986_run32 0 0 1 7 (-35352679045231) true = box27686_30_gram1986_right := by decide +kernel

private def box27686_30_gram1987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1986_left.bind (run row27686Orientation.signs 31 0x98b696759783975398438671537143719541762184a021a0849086b996b843a798b6a273a0738073914387a175a154a196718671a4715471a37143717031))).map Grid.toRows)
private def box27686_30_gram1987_run0 : Option (Grid 12) := box27686_30_gram1987_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1987_run0_eq : (box27686_30_gram1986_left.bind (run row27686Orientation.signs 31 0x98b696759783975398438671537143719541762184a021a0849086b996b843a798b6a273a0738073914387a175a154a196718671a4715471a37143717031)) = box27686_30_gram1987_run0 := by decide +kernel

private theorem box27686_30_gram1987_run : box27686_30_gram1986_left.bind (run row27686Orientation.signs 31 0x98b696759783975398438671537143719541762184a021a0849086b996b843a798b6a273a0738073914387a175a154a196718671a4715471a37143717031) = box27686_30_gram1987_run0 :=
  box27686_30_gram1987_run0_eq

def box27686_30_gram1987 : Tree 12 := .close 31 0x98b696759783975398438671537143719541762184a021a0849086b996b843a798b6a273a0738073914387a175a154a196718671a4715471a37143717031
private theorem box27686_30_gram1987_checked : box27686_30_gram1987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1986_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1987_run (by decide +kernel)

private def box27686_30_gram1988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1986_right.bind (run row27686Orientation.signs 28 0x60828072607287a17681608186718261762121a086b996b898b6617587a3827381732173a073807387a175a196718671a371a27170317621))).map Grid.toRows)
private def box27686_30_gram1988_run0 : Option (Grid 12) := box27686_30_gram1988_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1988_run0_eq : (box27686_30_gram1986_right.bind (run row27686Orientation.signs 28 0x60828072607287a17681608186718261762121a086b996b898b6617587a3827381732173a073807387a175a196718671a371a27170317621)) = box27686_30_gram1988_run0 := by decide +kernel

private theorem box27686_30_gram1988_run : box27686_30_gram1986_right.bind (run row27686Orientation.signs 28 0x60828072607287a17681608186718261762121a086b996b898b6617587a3827381732173a073807387a175a196718671a371a27170317621) = box27686_30_gram1988_run0 :=
  box27686_30_gram1988_run0_eq

def box27686_30_gram1988 : Tree 12 := .close 28 0x60828072607287a17681608186718261762121a086b996b898b6617587a3827381732173a073807387a175a196718671a371a27170317621
private theorem box27686_30_gram1988_checked : box27686_30_gram1988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1986_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1988_run (by decide +kernel)

def box27686_30_gram1986 : Tree 12 := .split 51 0x96b86175978387a186717621983061758173807387a176216175817387a17621617581737621617587a1762161757621617576216175817387a176216175762161758173763261a5a6539143635287a16371537143a7617552738173765387a175a1a471a371 1 7 (-35352679045231) box27686_30_gram1987 box27686_30_gram1988
private theorem box27686_30_gram1986_checked : box27686_30_gram1986.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1982_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1986_run box27686_30_gram1986_left_eq box27686_30_gram1986_right_eq box27686_30_gram1987_checked box27686_30_gram1988_checked

def box27686_30_gram1982 : Tree 12 := .split 8 0x63722173765363723270607253717031 1 10 (80399494131143) box27686_30_gram1983 box27686_30_gram1986
private theorem box27686_30_gram1982_checked : box27686_30_gram1982.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1981_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1982_run box27686_30_gram1982_left_eq box27686_30_gram1982_right_eq box27686_30_gram1983_checked box27686_30_gram1986_checked

private def box27686_30_gram1989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1981_right.bind (run row27686Orientation.signs 16 0x7653637076536370217376536372405150313270507376536372607253717031))).map Grid.toRows)
private def box27686_30_gram1989_run0 : Option (Grid 12) := box27686_30_gram1989_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1989_run0_eq : (box27686_30_gram1981_right.bind (run row27686Orientation.signs 16 0x7653637076536370217376536372405150313270507376536372607253717031)) = box27686_30_gram1989_run0 := by decide +kernel

private theorem box27686_30_gram1989_run : box27686_30_gram1981_right.bind (run row27686Orientation.signs 16 0x7653637076536370217376536372405150313270507376536372607253717031) = box27686_30_gram1989_run0 :=
  box27686_30_gram1989_run0_eq

private def box27686_30_gram1989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1989_run0 0 0 1 10 (80399494131143) false).map Grid.toRows)
private def box27686_30_gram1989_left : Option (Grid 12) := box27686_30_gram1989_leftRows.map Grid.ofRows
private theorem box27686_30_gram1989_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1989_run0 0 0 1 10 (80399494131143) false = box27686_30_gram1989_left := by decide +kernel

private def box27686_30_gram1989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1989_run0 0 0 1 10 (80399494131143) true).map Grid.toRows)
private def box27686_30_gram1989_right : Option (Grid 12) := box27686_30_gram1989_rightRows.map Grid.ofRows
private theorem box27686_30_gram1989_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1989_run0 0 0 1 10 (80399494131143) true = box27686_30_gram1989_right := by decide +kernel

private def box27686_30_gram1990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1989_left.bind (run row27686Orientation.signs 25 0x61757632637060737632637060737632637081736173763287a1637098308173807360736372763287a163716370617575a1))).map Grid.toRows)
private def box27686_30_gram1990_run0 : Option (Grid 12) := box27686_30_gram1990_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1990_run0_eq : (box27686_30_gram1989_left.bind (run row27686Orientation.signs 25 0x61757632637060737632637060737632637081736173763287a1637098308173807360736372763287a163716370617575a1)) = box27686_30_gram1990_run0 := by decide +kernel

private theorem box27686_30_gram1990_run : box27686_30_gram1989_left.bind (run row27686Orientation.signs 25 0x61757632637060737632637060737632637081736173763287a1637098308173807360736372763287a163716370617575a1) = box27686_30_gram1990_run0 :=
  box27686_30_gram1990_run0_eq

private def box27686_30_gram1990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1990_run0 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram1990_left : Option (Grid 12) := box27686_30_gram1990_leftRows.map Grid.ofRows
private theorem box27686_30_gram1990_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1990_run0 0 0 1 7 (-35352679045231) false = box27686_30_gram1990_left := by decide +kernel

private def box27686_30_gram1990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1990_run0 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram1990_right : Option (Grid 12) := box27686_30_gram1990_rightRows.map Grid.ofRows
private theorem box27686_30_gram1990_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1990_run0 0 0 1 7 (-35352679045231) true = box27686_30_gram1990_right := by decide +kernel

private def box27686_30_gram1991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1990_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675978386739753984387a1537143719541762184a021a0637096b843a761758673a07391436072763275a1a4715471a37163714371a2717031))).map Grid.toRows)
private def box27686_30_gram1991_run0 : Option (Grid 12) := box27686_30_gram1991_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1991_run0_eq : (box27686_30_gram1990_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675978386739753984387a1537143719541762184a021a0637096b843a761758673a07391436072763275a1a4715471a37163714371a2717031)) = box27686_30_gram1991_run0 := by decide +kernel

private theorem box27686_30_gram1991_run : box27686_30_gram1990_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675978386739753984387a1537143719541762184a021a0637096b843a761758673a07391436072763275a1a4715471a37163714371a2717031) = box27686_30_gram1991_run0 :=
  box27686_30_gram1991_run0_eq

def box27686_30_gram1991 : Tree 12 := .close 32 0x86b996b898b69675978386739753984387a1537143719541762184a021a0637096b843a761758673a07391436072763275a1a4715471a37163714371a2717031
private theorem box27686_30_gram1991_checked : box27686_30_gram1991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1990_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1991_run (by decide +kernel)

private def box27686_30_gram1992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1990_right.bind (run row27686Orientation.signs 32 0x819798b69783817387a196718671762186b996b8967561759783867381732173914387a195716371762121a063703270983043a7617597838173a0738073607391439043607287a175a1a471a37163714371a27170317621))).map Grid.toRows)
private def box27686_30_gram1992_run0 : Option (Grid 12) := box27686_30_gram1992_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1992_run0_eq : (box27686_30_gram1990_right.bind (run row27686Orientation.signs 32 0x819798b69783817387a196718671762186b996b8967561759783867381732173914387a195716371762121a063703270983043a7617597838173a0738073607391439043607287a175a1a471a37163714371a27170317621)) = box27686_30_gram1992_run0 := by decide +kernel

private def box27686_30_gram1992_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1992_run0.bind (run row27686Orientation.signs 12 0x819798b69783817387a196718671762186b996b896756175))).map Grid.toRows)
private def box27686_30_gram1992_run32 : Option (Grid 12) := box27686_30_gram1992_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1992_run32_eq : (box27686_30_gram1992_run0.bind (run row27686Orientation.signs 12 0x819798b69783817387a196718671762186b996b896756175)) = box27686_30_gram1992_run32 := by decide +kernel

private theorem box27686_30_gram1992_run : box27686_30_gram1990_right.bind (run row27686Orientation.signs 44 0x819798b69783817387a196718671762186b996b8967561759783867381732173914387a195716371762121a063703270983043a7617597838173a0738073607391439043607287a175a1a471a37163714371a27170317621) = box27686_30_gram1992_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x819798b69783817387a196718671762186b996b8967561759783867381732173914387a195716371762121a063703270983043a7617597838173a0738073607391439043607287a175a1a471a37163714371a27170317621 box27686_30_gram1992_run0_eq (box27686_30_gram1992_run32_eq)

def box27686_30_gram1992 : Tree 12 := .close 44 0x819798b69783817387a196718671762186b996b8967561759783867381732173914387a195716371762121a063703270983043a7617597838173a0738073607391439043607287a175a1a471a37163714371a27170317621
private theorem box27686_30_gram1992_checked : box27686_30_gram1992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1990_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1992_run (by decide +kernel)

def box27686_30_gram1990 : Tree 12 := .split 25 0x61757632637060737632637060737632637081736173763287a1637098308173807360736372763287a163716370617575a1 1 7 (-35352679045231) box27686_30_gram1991 box27686_30_gram1992
private theorem box27686_30_gram1990_checked : box27686_30_gram1990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1989_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1990_run box27686_30_gram1990_left_eq box27686_30_gram1990_right_eq box27686_30_gram1991_checked box27686_30_gram1992_checked

private def box27686_30_gram1993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1989_right.bind (run row27686Orientation.signs 32 0x64909680648086b996b860a898b664a5a671967186717621849086b996b898b6617596718671762196b861758671762121a06175762198306175a271762121a061759783617380739143763287a184a14051503143906370817360736372763287a150a1547163715371a27184a021a084906370983043a7a67561758173a0738073765387a175a154a1a471a371a2716370))).map Grid.toRows)
private def box27686_30_gram1993_run0 : Option (Grid 12) := box27686_30_gram1993_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1993_run0_eq : (box27686_30_gram1989_right.bind (run row27686Orientation.signs 32 0x64909680648086b996b860a898b664a5a671967186717621849086b996b898b6617596718671762196b861758671762121a06175762198306175a271762121a061759783617380739143763287a184a14051503143906370817360736372763287a150a1547163715371a27184a021a084906370983043a7a67561758173a0738073765387a175a154a1a471a371a2716370)) = box27686_30_gram1993_run0 := by decide +kernel

private def box27686_30_gram1993_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1993_run0.bind (run row27686Orientation.signs 32 0x64909680648086b996b860a898b664a5a671967186717621849086b996b898b6617596718671762196b861758671762121a06175762198306175a271762121a061759783617380739143763287a184a14051))).map Grid.toRows)
private def box27686_30_gram1993_run32 : Option (Grid 12) := box27686_30_gram1993_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1993_run32_eq : (box27686_30_gram1993_run0.bind (run row27686Orientation.signs 32 0x64909680648086b996b860a898b664a5a671967186717621849086b996b898b6617596718671762196b861758671762121a06175762198306175a271762121a061759783617380739143763287a184a14051)) = box27686_30_gram1993_run32 := by decide +kernel

private def box27686_30_gram1993_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1993_run32.bind (run row27686Orientation.signs 9 0x64909680648086b996b860a898b664a5a671))).map Grid.toRows)
private def box27686_30_gram1993_run64 : Option (Grid 12) := box27686_30_gram1993_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1993_run64_eq : (box27686_30_gram1993_run32.bind (run row27686Orientation.signs 9 0x64909680648086b996b860a898b664a5a671)) = box27686_30_gram1993_run64 := by decide +kernel

private theorem box27686_30_gram1993_run : box27686_30_gram1989_right.bind (run row27686Orientation.signs 73 0x64909680648086b996b860a898b664a5a671967186717621849086b996b898b6617596718671762196b861758671762121a06175762198306175a271762121a061759783617380739143763287a184a14051503143906370817360736372763287a150a1547163715371a27184a021a084906370983043a7a67561758173a0738073765387a175a154a1a471a371a2716370) = box27686_30_gram1993_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x64909680648086b996b860a898b664a5a671967186717621849086b996b898b6617596718671762196b861758671762121a06175762198306175a271762121a061759783617380739143763287a184a14051503143906370817360736372763287a150a1547163715371a27184a021a084906370983043a7a67561758173a0738073765387a175a154a1a471a371a2716370 box27686_30_gram1993_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x64909680648086b996b860a898b664a5a671967186717621849086b996b898b6617596718671762196b861758671762121a06175762198306175a271762121a061759783617380739143763287a184a14051 box27686_30_gram1993_run32_eq (box27686_30_gram1993_run64_eq))

def box27686_30_gram1993 : Tree 12 := .close 73 0x64909680648086b996b860a898b664a5a671967186717621849086b996b898b6617596718671762196b861758671762121a06175762198306175a271762121a061759783617380739143763287a184a14051503143906370817360736372763287a150a1547163715371a27184a021a084906370983043a7a67561758173a0738073765387a175a154a1a471a371a2716370
private theorem box27686_30_gram1993_checked : box27686_30_gram1993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1989_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1993_run (by decide +kernel)

def box27686_30_gram1989 : Tree 12 := .split 16 0x7653637076536370217376536372405150313270507376536372607253717031 1 10 (80399494131143) box27686_30_gram1990 box27686_30_gram1993
private theorem box27686_30_gram1989_checked : box27686_30_gram1989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1981_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1989_run box27686_30_gram1989_left_eq box27686_30_gram1989_right_eq box27686_30_gram1990_checked box27686_30_gram1993_checked

def box27686_30_gram1981 : Tree 12 := .split 2 0x547175a1 3 7 (98063949202180) box27686_30_gram1982 box27686_30_gram1989
theorem box27686_30_gram1981_checked : box27686_30_gram1981.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1977_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1981_run box27686_30_gram1981_left_eq box27686_30_gram1981_right_eq box27686_30_gram1982_checked box27686_30_gram1989_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
