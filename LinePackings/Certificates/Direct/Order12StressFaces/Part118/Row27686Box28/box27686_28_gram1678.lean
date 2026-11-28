module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_28_gram1678_run : box27686_28_gram1664_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1664_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1664_right

private def box27686_28_gram1678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1664_right 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram1678_left : Option (Grid 12) := box27686_28_gram1678_leftRows.map Grid.ofRows
private theorem box27686_28_gram1678_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1664_right 0 0 1 7 (-39887057426491) false = box27686_28_gram1678_left := by decide +kernel

private def box27686_28_gram1678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1664_right 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram1678_right : Option (Grid 12) := box27686_28_gram1678_rightRows.map Grid.ofRows
private theorem box27686_28_gram1678_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1664_right 0 0 1 7 (-39887057426491) true = box27686_28_gram1678_right := by decide +kernel

private def box27686_28_gram1679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1678_left.bind (run row27686Orientation.signs 16 0x4031984080737653637254714371327084a743a787a387a175a1a471a3717031))).map Grid.toRows)
private def box27686_28_gram1679_run0 : Option (Grid 12) := box27686_28_gram1679_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1679_run0_eq : (box27686_28_gram1678_left.bind (run row27686Orientation.signs 16 0x4031984080737653637254714371327084a743a787a387a175a1a471a3717031)) = box27686_28_gram1679_run0 := by decide +kernel

private theorem box27686_28_gram1679_run : box27686_28_gram1678_left.bind (run row27686Orientation.signs 16 0x4031984080737653637254714371327084a743a787a387a175a1a471a3717031) = box27686_28_gram1679_run0 :=
  box27686_28_gram1679_run0_eq

private def box27686_28_gram1679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1679_run0 0 0 3 7 (73883828969325) false).map Grid.toRows)
private def box27686_28_gram1679_left : Option (Grid 12) := box27686_28_gram1679_leftRows.map Grid.ofRows
private theorem box27686_28_gram1679_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1679_run0 0 0 3 7 (73883828969325) false = box27686_28_gram1679_left := by decide +kernel

private def box27686_28_gram1679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1679_run0 0 0 3 7 (73883828969325) true).map Grid.toRows)
private def box27686_28_gram1679_right : Option (Grid 12) := box27686_28_gram1679_rightRows.map Grid.ofRows
private theorem box27686_28_gram1679_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1679_run0 0 0 3 7 (73883828969325) true = box27686_28_gram1679_right := by decide +kernel

private def box27686_28_gram1680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1679_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671637186217621984086b996b8617597838273807387a184a196718621762198406175819397838273975387a184a19541762184a0984061a58493819321738073a653765391436352534140313270984084a743a787a384935273a07380736372a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram1680_run0 : Option (Grid 12) := box27686_28_gram1680_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1680_run0_eq : (box27686_28_gram1679_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671637186217621984086b996b8617597838273807387a184a196718621762198406175819397838273975387a184a19541762184a0984061a58493819321738073a653765391436352534140313270984084a743a787a384935273a07380736372a3715371437170313270)) = box27686_28_gram1680_run0 := by decide +kernel

private def box27686_28_gram1680_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1680_run0.bind (run row27686Orientation.signs 26 0x63b996b8b39898b69671637186217621984086b996b8617597838273807387a184a1967186217621984061758193978382739753))).map Grid.toRows)
private def box27686_28_gram1680_run32 : Option (Grid 12) := box27686_28_gram1680_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1680_run32_eq : (box27686_28_gram1680_run0.bind (run row27686Orientation.signs 26 0x63b996b8b39898b69671637186217621984086b996b8617597838273807387a184a1967186217621984061758193978382739753)) = box27686_28_gram1680_run32 := by decide +kernel

private theorem box27686_28_gram1680_run : box27686_28_gram1679_left.bind (run row27686Orientation.signs 58 0x63b996b8b39898b69671637186217621984086b996b8617597838273807387a184a196718621762198406175819397838273975387a184a19541762184a0984061a58493819321738073a653765391436352534140313270984084a743a787a384935273a07380736372a3715371437170313270) = box27686_28_gram1680_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x63b996b8b39898b69671637186217621984086b996b8617597838273807387a184a196718621762198406175819397838273975387a184a19541762184a0984061a58493819321738073a653765391436352534140313270984084a743a787a384935273a07380736372a3715371437170313270 box27686_28_gram1680_run0_eq (box27686_28_gram1680_run32_eq)

def box27686_28_gram1680 : Tree 12 := .close 58 0x63b996b8b39898b69671637186217621984086b996b8617597838273807387a184a196718621762198406175819397838273975387a184a19541762184a0984061a58493819321738073a653765391436352534140313270984084a743a787a384935273a07380736372a3715371437170313270
private theorem box27686_28_gram1680_checked : box27686_28_gram1680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1679_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1680_run (by decide +kernel)

private def box27686_28_gram1681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1679_right.bind (run row27686Orientation.signs 18 0x9840635284a0849352738173217380734031327043a787a3a0736372a072a37153717031))).map Grid.toRows)
private def box27686_28_gram1681_run0 : Option (Grid 12) := box27686_28_gram1681_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1681_run0_eq : (box27686_28_gram1679_right.bind (run row27686Orientation.signs 18 0x9840635284a0849352738173217380734031327043a787a3a0736372a072a37153717031)) = box27686_28_gram1681_run0 := by decide +kernel

private theorem box27686_28_gram1681_run : box27686_28_gram1679_right.bind (run row27686Orientation.signs 18 0x9840635284a0849352738173217380734031327043a787a3a0736372a072a37153717031) = box27686_28_gram1681_run0 :=
  box27686_28_gram1681_run0_eq

private def box27686_28_gram1681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1681_run0 0 0 1 10 (113325084851051) false).map Grid.toRows)
private def box27686_28_gram1681_left : Option (Grid 12) := box27686_28_gram1681_leftRows.map Grid.ofRows
private theorem box27686_28_gram1681_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1681_run0 0 0 1 10 (113325084851051) false = box27686_28_gram1681_left := by decide +kernel

private def box27686_28_gram1681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1681_run0 0 0 1 10 (113325084851051) true).map Grid.toRows)
private def box27686_28_gram1681_right : Option (Grid 12) := box27686_28_gram1681_rightRows.map Grid.ofRows
private theorem box27686_28_gram1681_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1681_run0 0 0 1 10 (113325084851051) true = box27686_28_gram1681_right := by decide +kernel

private def box27686_28_gram1682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1681_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967597539671867195719541762196b88675617598a38193978385739143534186217621a94061a587a38273a653765387a175a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1682_run0 : Option (Grid 12) := box27686_28_gram1682_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1682_run0_eq : (box27686_28_gram1681_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967597539671867195719541762196b88675617598a38193978385739143534186217621a94061a587a38273a653765387a175a154a1a471a371)) = box27686_28_gram1682_run0 := by decide +kernel

private theorem box27686_28_gram1682_run : box27686_28_gram1681_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967597539671867195719541762196b88675617598a38193978385739143534186217621a94061a587a38273a653765387a175a154a1a471a371) = box27686_28_gram1682_run0 :=
  box27686_28_gram1682_run0_eq

def box27686_28_gram1682 : Tree 12 := .close 32 0x86b996b898b6967597539671867195719541762196b88675617598a38193978385739143534186217621a94061a587a38273a653765387a175a154a1a471a371
private theorem box27686_28_gram1682_checked : box27686_28_gram1682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1681_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1682_run (by decide +kernel)

private def box27686_28_gram1683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1681_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759753967195418621762196b88675617598a381939783857382739143537186217621a94043a761a587a3a9838273a073a653765387a175a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1683_run0 : Option (Grid 12) := box27686_28_gram1683_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1683_run0_eq : (box27686_28_gram1681_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759753967195418621762196b88675617598a381939783857382739143537186217621a94043a761a587a3a9838273a073a653765387a175a154a1a471a371)) = box27686_28_gram1683_run0 := by decide +kernel

private def box27686_28_gram1683_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1683_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6))).map Grid.toRows)
private def box27686_28_gram1683_run32 : Option (Grid 12) := box27686_28_gram1683_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1683_run32_eq : (box27686_28_gram1683_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6)) = box27686_28_gram1683_run32 := by decide +kernel

private theorem box27686_28_gram1683_run : box27686_28_gram1681_right.bind (run row27686Orientation.signs 35 0x86b996b898b696759753967195418621762196b88675617598a381939783857382739143537186217621a94043a761a587a3a9838273a073a653765387a175a154a1a471a371) = box27686_28_gram1683_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x86b996b898b696759753967195418621762196b88675617598a381939783857382739143537186217621a94043a761a587a3a9838273a073a653765387a175a154a1a471a371 box27686_28_gram1683_run0_eq (box27686_28_gram1683_run32_eq)

def box27686_28_gram1683 : Tree 12 := .close 35 0x86b996b898b696759753967195418621762196b88675617598a381939783857382739143537186217621a94043a761a587a3a9838273a073a653765387a175a154a1a471a371
private theorem box27686_28_gram1683_checked : box27686_28_gram1683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1681_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1683_run (by decide +kernel)

def box27686_28_gram1681 : Tree 12 := .split 18 0x9840635284a0849352738173217380734031327043a787a3a0736372a072a37153717031 1 10 (113325084851051) box27686_28_gram1682 box27686_28_gram1683
private theorem box27686_28_gram1681_checked : box27686_28_gram1681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1679_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1681_run box27686_28_gram1681_left_eq box27686_28_gram1681_right_eq box27686_28_gram1682_checked box27686_28_gram1683_checked

def box27686_28_gram1679 : Tree 12 := .split 16 0x4031984080737653637254714371327084a743a787a387a175a1a471a3717031 3 7 (73883828969325) box27686_28_gram1680 box27686_28_gram1681
private theorem box27686_28_gram1679_checked : box27686_28_gram1679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1678_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1679_run box27686_28_gram1679_left_eq box27686_28_gram1679_right_eq box27686_28_gram1680_checked box27686_28_gram1681_checked

private def box27686_28_gram1684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1678_right.bind (run row27686Orientation.signs 7 0x637253717651327075a1a4717031))).map Grid.toRows)
private def box27686_28_gram1684_run0 : Option (Grid 12) := box27686_28_gram1684_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1684_run0_eq : (box27686_28_gram1678_right.bind (run row27686Orientation.signs 7 0x637253717651327075a1a4717031)) = box27686_28_gram1684_run0 := by decide +kernel

private theorem box27686_28_gram1684_run : box27686_28_gram1678_right.bind (run row27686Orientation.signs 7 0x637253717651327075a1a4717031) = box27686_28_gram1684_run0 :=
  box27686_28_gram1684_run0_eq

private def box27686_28_gram1684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1684_run0 0 0 3 7 (73883828969325) false).map Grid.toRows)
private def box27686_28_gram1684_left : Option (Grid 12) := box27686_28_gram1684_leftRows.map Grid.ofRows
private theorem box27686_28_gram1684_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1684_run0 0 0 3 7 (73883828969325) false = box27686_28_gram1684_left := by decide +kernel

private def box27686_28_gram1684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1684_run0 0 0 3 7 (73883828969325) true).map Grid.toRows)
private def box27686_28_gram1684_right : Option (Grid 12) := box27686_28_gram1684_rightRows.map Grid.ofRows
private theorem box27686_28_gram1684_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1684_run0 0 0 3 7 (73883828969325) true = box27686_28_gram1684_right := by decide +kernel

private def box27686_28_gram1685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1684_left.bind (run row27686Orientation.signs 28 0x76216175817387a1762184a76175817387a17621974061a581732173a6537653914363524031327043a787a35273a072a371537197317031))).map Grid.toRows)
private def box27686_28_gram1685_run0 : Option (Grid 12) := box27686_28_gram1685_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1685_run0_eq : (box27686_28_gram1684_left.bind (run row27686Orientation.signs 28 0x76216175817387a1762184a76175817387a17621974061a581732173a6537653914363524031327043a787a35273a072a371537197317031)) = box27686_28_gram1685_run0 := by decide +kernel

private theorem box27686_28_gram1685_run : box27686_28_gram1684_left.bind (run row27686Orientation.signs 28 0x76216175817387a1762184a76175817387a17621974061a581732173a6537653914363524031327043a787a35273a072a371537197317031) = box27686_28_gram1685_run0 :=
  box27686_28_gram1685_run0_eq

private def box27686_28_gram1685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1685_run0 0 0 1 10 (113325084851051) false).map Grid.toRows)
private def box27686_28_gram1685_left : Option (Grid 12) := box27686_28_gram1685_leftRows.map Grid.ofRows
private theorem box27686_28_gram1685_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1685_run0 0 0 1 10 (113325084851051) false = box27686_28_gram1685_left := by decide +kernel

private def box27686_28_gram1685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1685_run0 0 0 1 10 (113325084851051) true).map Grid.toRows)
private def box27686_28_gram1685_right : Option (Grid 12) := box27686_28_gram1685_rightRows.map Grid.ofRows
private theorem box27686_28_gram1685_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1685_run0 0 0 1 10 (113325084851051) true = box27686_28_gram1685_right := by decide +kernel

private def box27686_28_gram1686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1685_left.bind (run row27686Orientation.signs 32 0x6082807260727062768160818671826186b996b898b661a596759783827381738073975387a1a68186719541984096b8617581738073914387a184a196718671537140517621984043a7a675617581738073507387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1686_run0 : Option (Grid 12) := box27686_28_gram1686_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1686_run0_eq : (box27686_28_gram1685_left.bind (run row27686Orientation.signs 32 0x6082807260727062768160818671826186b996b898b661a596759783827381738073975387a1a68186719541984096b8617581738073914387a184a196718671537140517621984043a7a675617581738073507387a175a184a154a1a471a371)) = box27686_28_gram1686_run0 := by decide +kernel

private def box27686_28_gram1686_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1686_run0.bind (run row27686Orientation.signs 16 0x6082807260727062768160818671826186b996b898b661a59675978382738173))).map Grid.toRows)
private def box27686_28_gram1686_run32 : Option (Grid 12) := box27686_28_gram1686_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1686_run32_eq : (box27686_28_gram1686_run0.bind (run row27686Orientation.signs 16 0x6082807260727062768160818671826186b996b898b661a59675978382738173)) = box27686_28_gram1686_run32 := by decide +kernel

private theorem box27686_28_gram1686_run : box27686_28_gram1685_left.bind (run row27686Orientation.signs 48 0x6082807260727062768160818671826186b996b898b661a596759783827381738073975387a1a68186719541984096b8617581738073914387a184a196718671537140517621984043a7a675617581738073507387a175a184a154a1a471a371) = box27686_28_gram1686_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x6082807260727062768160818671826186b996b898b661a596759783827381738073975387a1a68186719541984096b8617581738073914387a184a196718671537140517621984043a7a675617581738073507387a175a184a154a1a471a371 box27686_28_gram1686_run0_eq (box27686_28_gram1686_run32_eq)

def box27686_28_gram1686 : Tree 12 := .close 48 0x6082807260727062768160818671826186b996b898b661a596759783827381738073975387a1a68186719541984096b8617581738073914387a184a196718671537140517621984043a7a675617581738073507387a175a184a154a1a471a371
private theorem box27686_28_gram1686_checked : box27686_28_gram1686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1685_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1686_run (by decide +kernel)

private def box27686_28_gram1687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1685_right.bind (run row27686Orientation.signs 32 0x8162826186b996b898b696756175978382738173975387a186719541762132a0984096b86175a273817321738073914387a184a19671867153714031762132a0984043a7617587a3a2738173a073807387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1687_run0 : Option (Grid 12) := box27686_28_gram1687_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1687_run0_eq : (box27686_28_gram1685_right.bind (run row27686Orientation.signs 32 0x8162826186b996b898b696756175978382738173975387a186719541762132a0984096b86175a273817321738073914387a184a19671867153714031762132a0984043a7617587a3a2738173a073807387a175a184a154a1a471a371)) = box27686_28_gram1687_run0 := by decide +kernel

private def box27686_28_gram1687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1687_run0.bind (run row27686Orientation.signs 14 0x8162826186b996b898b696756175978382738173975387a186719541))).map Grid.toRows)
private def box27686_28_gram1687_run32 : Option (Grid 12) := box27686_28_gram1687_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1687_run32_eq : (box27686_28_gram1687_run0.bind (run row27686Orientation.signs 14 0x8162826186b996b898b696756175978382738173975387a186719541)) = box27686_28_gram1687_run32 := by decide +kernel

private theorem box27686_28_gram1687_run : box27686_28_gram1685_right.bind (run row27686Orientation.signs 46 0x8162826186b996b898b696756175978382738173975387a186719541762132a0984096b86175a273817321738073914387a184a19671867153714031762132a0984043a7617587a3a2738173a073807387a175a184a154a1a471a371) = box27686_28_gram1687_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x8162826186b996b898b696756175978382738173975387a186719541762132a0984096b86175a273817321738073914387a184a19671867153714031762132a0984043a7617587a3a2738173a073807387a175a184a154a1a471a371 box27686_28_gram1687_run0_eq (box27686_28_gram1687_run32_eq)

def box27686_28_gram1687 : Tree 12 := .close 46 0x8162826186b996b898b696756175978382738173975387a186719541762132a0984096b86175a273817321738073914387a184a19671867153714031762132a0984043a7617587a3a2738173a073807387a175a184a154a1a471a371
private theorem box27686_28_gram1687_checked : box27686_28_gram1687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1685_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1687_run (by decide +kernel)

def box27686_28_gram1685 : Tree 12 := .split 28 0x76216175817387a1762184a76175817387a17621974061a581732173a6537653914363524031327043a787a35273a072a371537197317031 1 10 (113325084851051) box27686_28_gram1686 box27686_28_gram1687
private theorem box27686_28_gram1685_checked : box27686_28_gram1685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1684_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1685_run box27686_28_gram1685_left_eq box27686_28_gram1685_right_eq box27686_28_gram1686_checked box27686_28_gram1687_checked

private def box27686_28_gram1688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1684_right.bind (run row27686Orientation.signs 18 0x76216175762161a581732173a6537653635287a14031327043a787a35273a072a3717031))).map Grid.toRows)
private def box27686_28_gram1688_run0 : Option (Grid 12) := box27686_28_gram1688_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1688_run0_eq : (box27686_28_gram1684_right.bind (run row27686Orientation.signs 18 0x76216175762161a581732173a6537653635287a14031327043a787a35273a072a3717031)) = box27686_28_gram1688_run0 := by decide +kernel

private theorem box27686_28_gram1688_run : box27686_28_gram1684_right.bind (run row27686Orientation.signs 18 0x76216175762161a581732173a6537653635287a14031327043a787a35273a072a3717031) = box27686_28_gram1688_run0 :=
  box27686_28_gram1688_run0_eq

private def box27686_28_gram1688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1688_run0 0 0 1 10 (113325084851051) false).map Grid.toRows)
private def box27686_28_gram1688_left : Option (Grid 12) := box27686_28_gram1688_leftRows.map Grid.ofRows
private theorem box27686_28_gram1688_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1688_run0 0 0 1 10 (113325084851051) false = box27686_28_gram1688_left := by decide +kernel

private def box27686_28_gram1688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1688_run0 0 0 1 10 (113325084851051) true).map Grid.toRows)
private def box27686_28_gram1688_right : Option (Grid 12) := box27686_28_gram1688_rightRows.map Grid.ofRows
private theorem box27686_28_gram1688_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1688_run0 0 0 1 10 (113325084851051) true = box27686_28_gram1688_right := by decide +kernel

private def box27686_28_gram1689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1688_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b69675978381738073975387a186719541984096b8617581738073914387a184a1867140517621984084a743a7617587a381738073507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1689_run0 : Option (Grid 12) := box27686_28_gram1689_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1689_run0_eq : (box27686_28_gram1688_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b69675978381738073975387a186719541984096b8617581738073914387a184a1867140517621984084a743a7617587a381738073507387a175a154a1a471a371)) = box27686_28_gram1689_run0 := by decide +kernel

private def box27686_28_gram1689_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1689_run0.bind (run row27686Orientation.signs 6 0x70627681608186b996b898b6))).map Grid.toRows)
private def box27686_28_gram1689_run32 : Option (Grid 12) := box27686_28_gram1689_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1689_run32_eq : (box27686_28_gram1689_run0.bind (run row27686Orientation.signs 6 0x70627681608186b996b898b6)) = box27686_28_gram1689_run32 := by decide +kernel

private theorem box27686_28_gram1689_run : box27686_28_gram1688_left.bind (run row27686Orientation.signs 38 0x70627681608186b996b898b69675978381738073975387a186719541984096b8617581738073914387a184a1867140517621984084a743a7617587a381738073507387a175a154a1a471a371) = box27686_28_gram1689_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x70627681608186b996b898b69675978381738073975387a186719541984096b8617581738073914387a184a1867140517621984084a743a7617587a381738073507387a175a154a1a471a371 box27686_28_gram1689_run0_eq (box27686_28_gram1689_run32_eq)

def box27686_28_gram1689 : Tree 12 := .close 38 0x70627681608186b996b898b69675978381738073975387a186719541984096b8617581738073914387a184a1867140517621984084a743a7617587a381738073507387a175a154a1a471a371
private theorem box27686_28_gram1689_checked : box27686_28_gram1689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1688_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1689_run (by decide +kernel)

private def box27686_28_gram1690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1688_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b696756175975387a1867195417621984096b86175817321738073914384a1867153714031762132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1690_run0 : Option (Grid 12) := box27686_28_gram1690_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1690_run0_eq : (box27686_28_gram1688_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b696756175975387a1867195417621984096b86175817321738073914384a1867153714031762132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371)) = box27686_28_gram1690_run0 := by decide +kernel

private def box27686_28_gram1690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1690_run0.bind (run row27686Orientation.signs 8 0x70627681608186b996b898b696756175))).map Grid.toRows)
private def box27686_28_gram1690_run32 : Option (Grid 12) := box27686_28_gram1690_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1690_run32_eq : (box27686_28_gram1690_run0.bind (run row27686Orientation.signs 8 0x70627681608186b996b898b696756175)) = box27686_28_gram1690_run32 := by decide +kernel

private theorem box27686_28_gram1690_run : box27686_28_gram1688_right.bind (run row27686Orientation.signs 40 0x70627681608186b996b898b696756175975387a1867195417621984096b86175817321738073914384a1867153714031762132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371) = box27686_28_gram1690_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x70627681608186b996b898b696756175975387a1867195417621984096b86175817321738073914384a1867153714031762132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371 box27686_28_gram1690_run0_eq (box27686_28_gram1690_run32_eq)

def box27686_28_gram1690 : Tree 12 := .close 40 0x70627681608186b996b898b696756175975387a1867195417621984096b86175817321738073914384a1867153714031762132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371
private theorem box27686_28_gram1690_checked : box27686_28_gram1690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1688_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1690_run (by decide +kernel)

def box27686_28_gram1688 : Tree 12 := .split 18 0x76216175762161a581732173a6537653635287a14031327043a787a35273a072a3717031 1 10 (113325084851051) box27686_28_gram1689 box27686_28_gram1690
private theorem box27686_28_gram1688_checked : box27686_28_gram1688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1684_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1688_run box27686_28_gram1688_left_eq box27686_28_gram1688_right_eq box27686_28_gram1689_checked box27686_28_gram1690_checked

def box27686_28_gram1684 : Tree 12 := .split 7 0x637253717651327075a1a4717031 3 7 (73883828969325) box27686_28_gram1685 box27686_28_gram1688
private theorem box27686_28_gram1684_checked : box27686_28_gram1684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1678_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1684_run box27686_28_gram1684_left_eq box27686_28_gram1684_right_eq box27686_28_gram1685_checked box27686_28_gram1688_checked

def box27686_28_gram1678 : Tree 12 := .split 0 0x0 1 7 (-39887057426491) box27686_28_gram1679 box27686_28_gram1684
theorem box27686_28_gram1678_checked : box27686_28_gram1678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1664_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1678_run box27686_28_gram1678_left_eq box27686_28_gram1678_right_eq box27686_28_gram1679_checked box27686_28_gram1684_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
