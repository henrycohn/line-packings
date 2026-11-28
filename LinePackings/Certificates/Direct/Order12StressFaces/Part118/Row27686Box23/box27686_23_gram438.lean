module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram437_left.bind (run row27686Orientation.signs 8 0x9143437195417341437575a154a1a471))).map Grid.toRows)
private def box27686_23_gram438_run0 : Option (Grid 12) := box27686_23_gram438_run0Rows.map Grid.ofRows
private theorem box27686_23_gram438_run0_eq : (box27686_23_gram437_left.bind (run row27686Orientation.signs 8 0x9143437195417341437575a154a1a471)) = box27686_23_gram438_run0 := by decide +kernel

private theorem box27686_23_gram438_run : box27686_23_gram437_left.bind (run row27686Orientation.signs 8 0x9143437195417341437575a154a1a471) = box27686_23_gram438_run0 :=
  box27686_23_gram438_run0_eq

private def box27686_23_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram438_run0 0 0 1 10 (137941846381778) false).map Grid.toRows)
private def box27686_23_gram438_left : Option (Grid 12) := box27686_23_gram438_leftRows.map Grid.ofRows
private theorem box27686_23_gram438_left_eq : splitChild? row27686Orientation.signs box27686_23_gram438_run0 0 0 1 10 (137941846381778) false = box27686_23_gram438_left := by decide +kernel

private def box27686_23_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram438_run0 0 0 1 10 (137941846381778) true).map Grid.toRows)
private def box27686_23_gram438_right : Option (Grid 12) := box27686_23_gram438_rightRows.map Grid.ofRows
private theorem box27686_23_gram438_right_eq : splitChild? row27686Orientation.signs box27686_23_gram438_run0 0 0 1 10 (137941846381778) true = box27686_23_gram438_right := by decide +kernel

private theorem box27686_23_gram439_run : box27686_23_gram438_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram438_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram438_left

private def box27686_23_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram438_left 0 0 1 7 (-97493247912222) false).map Grid.toRows)
private def box27686_23_gram439_left : Option (Grid 12) := box27686_23_gram439_leftRows.map Grid.ofRows
private theorem box27686_23_gram439_left_eq : splitChild? row27686Orientation.signs box27686_23_gram438_left 0 0 1 7 (-97493247912222) false = box27686_23_gram439_left := by decide +kernel

private def box27686_23_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram438_left 0 0 1 7 (-97493247912222) true).map Grid.toRows)
private def box27686_23_gram439_right : Option (Grid 12) := box27686_23_gram439_rightRows.map Grid.ofRows
private theorem box27686_23_gram439_right_eq : splitChild? row27686Orientation.signs box27686_23_gram438_left 0 0 1 7 (-97493247912222) true = box27686_23_gram439_right := by decide +kernel

private def box27686_23_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram439_left.bind (run row27686Orientation.signs 24 0x9840849380919840849391738091974080a3a07390438471a041983184317031403187a39143a471a371437197417341))).map Grid.toRows)
private def box27686_23_gram440_run0 : Option (Grid 12) := box27686_23_gram440_run0Rows.map Grid.ofRows
private theorem box27686_23_gram440_run0_eq : (box27686_23_gram439_left.bind (run row27686Orientation.signs 24 0x9840849380919840849391738091974080a3a07390438471a041983184317031403187a39143a471a371437197417341)) = box27686_23_gram440_run0 := by decide +kernel

private theorem box27686_23_gram440_run : box27686_23_gram439_left.bind (run row27686Orientation.signs 24 0x9840849380919840849391738091974080a3a07390438471a041983184317031403187a39143a471a371437197417341) = box27686_23_gram440_run0 :=
  box27686_23_gram440_run0_eq

private def box27686_23_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram440_run0 0 0 1 10 (127536657571931) false).map Grid.toRows)
private def box27686_23_gram440_left : Option (Grid 12) := box27686_23_gram440_leftRows.map Grid.ofRows
private theorem box27686_23_gram440_left_eq : splitChild? row27686Orientation.signs box27686_23_gram440_run0 0 0 1 10 (127536657571931) false = box27686_23_gram440_left := by decide +kernel

private def box27686_23_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram440_run0 0 0 1 10 (127536657571931) true).map Grid.toRows)
private def box27686_23_gram440_right : Option (Grid 12) := box27686_23_gram440_rightRows.map Grid.ofRows
private theorem box27686_23_gram440_right_eq : splitChild? row27686Orientation.signs box27686_23_gram440_run0 0 0 1 10 (127536657571931) true = box27686_23_gram440_right := by decide +kernel

private def box27686_23_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram440_left.bind (run row27686Orientation.signs 32 0x705275327031327073a852b6b265b573b2735273b753b781874173a8b398b1a587a39873b5738173ba81b7818741a341a49032709740b7a873a8b398b19884a787a390a3a983987391738173a091ba818741a3417031a49073a8b19884a7b1a587a390a3a983b5738173a0918741a341a490914084a787a390a3a983b7838173a0918741a341a490a940b39884a7b79497a387a390a3a98398738173a091a341a490a940914087a390a3a983a091a341a49090a387938493a983a091a3415031a490a9409840914090a380a3a983a0915371a341a0415041a940984080a3a98375a154a1a471a341))).map Grid.toRows)
private def box27686_23_gram441_run0 : Option (Grid 12) := box27686_23_gram441_run0Rows.map Grid.ofRows
private theorem box27686_23_gram441_run0_eq : (box27686_23_gram440_left.bind (run row27686Orientation.signs 32 0x705275327031327073a852b6b265b573b2735273b753b781874173a8b398b1a587a39873b5738173ba81b7818741a341a49032709740b7a873a8b398b19884a787a390a3a983987391738173a091ba818741a3417031a49073a8b19884a7b1a587a390a3a983b5738173a0918741a341a490914084a787a390a3a983b7838173a0918741a341a490a940b39884a7b79497a387a390a3a98398738173a091a341a490a940914087a390a3a983a091a341a49090a387938493a983a091a3415031a490a9409840914090a380a3a983a0915371a341a0415041a940984080a3a98375a154a1a471a341)) = box27686_23_gram441_run0 := by decide +kernel

private def box27686_23_gram441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram441_run0.bind (run row27686Orientation.signs 32 0x705275327031327073a852b6b265b573b2735273b753b781874173a8b398b1a587a39873b5738173ba81b7818741a341a49032709740b7a873a8b398b19884a787a390a3a983987391738173a091ba818741a3417031a49073a8b19884a7b1a587a390a3a983b5738173a0918741a341a490914084a787a390a3a983b7838173a0918741a341a490a940b39884a7b79497a387a390a3a98398738173a091a341a490a940914087a3))).map Grid.toRows)
private def box27686_23_gram441_run32 : Option (Grid 12) := box27686_23_gram441_run32Rows.map Grid.ofRows
private theorem box27686_23_gram441_run32_eq : (box27686_23_gram441_run0.bind (run row27686Orientation.signs 32 0x705275327031327073a852b6b265b573b2735273b753b781874173a8b398b1a587a39873b5738173ba81b7818741a341a49032709740b7a873a8b398b19884a787a390a3a983987391738173a091ba818741a3417031a49073a8b19884a7b1a587a390a3a983b5738173a0918741a341a490914084a787a390a3a983b7838173a0918741a341a490a940b39884a7b79497a387a390a3a98398738173a091a341a490a940914087a3)) = box27686_23_gram441_run32 := by decide +kernel

private def box27686_23_gram441_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram441_run32.bind (run row27686Orientation.signs 32 0x705275327031327073a852b6b265b573b2735273b753b781874173a8b398b1a587a39873b5738173ba81b7818741a341a49032709740b7a873a8b398b19884a787a390a3a983987391738173a091ba818741a3417031a49073a8b19884a7b1a587a390a3a983b573))).map Grid.toRows)
private def box27686_23_gram441_run64 : Option (Grid 12) := box27686_23_gram441_run64Rows.map Grid.ofRows
private theorem box27686_23_gram441_run64_eq : (box27686_23_gram441_run32.bind (run row27686Orientation.signs 32 0x705275327031327073a852b6b265b573b2735273b753b781874173a8b398b1a587a39873b5738173ba81b7818741a341a49032709740b7a873a8b398b19884a787a390a3a983987391738173a091ba818741a3417031a49073a8b19884a7b1a587a390a3a983b573)) = box27686_23_gram441_run64 := by decide +kernel

private def box27686_23_gram441_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram441_run64.bind (run row27686Orientation.signs 20 0x705275327031327073a852b6b265b573b2735273b753b781874173a8b398b1a587a39873b5738173))).map Grid.toRows)
private def box27686_23_gram441_run96 : Option (Grid 12) := box27686_23_gram441_run96Rows.map Grid.ofRows
private theorem box27686_23_gram441_run96_eq : (box27686_23_gram441_run64.bind (run row27686Orientation.signs 20 0x705275327031327073a852b6b265b573b2735273b753b781874173a8b398b1a587a39873b5738173)) = box27686_23_gram441_run96 := by decide +kernel

private theorem box27686_23_gram441_run : box27686_23_gram440_left.bind (run row27686Orientation.signs 116 0x705275327031327073a852b6b265b573b2735273b753b781874173a8b398b1a587a39873b5738173ba81b7818741a341a49032709740b7a873a8b398b19884a787a390a3a983987391738173a091ba818741a3417031a49073a8b19884a7b1a587a390a3a983b5738173a0918741a341a490914084a787a390a3a983b7838173a0918741a341a490a940b39884a7b79497a387a390a3a98398738173a091a341a490a940914087a390a3a983a091a341a49090a387938493a983a091a3415031a490a9409840914090a380a3a983a0915371a341a0415041a940984080a3a98375a154a1a471a341) = box27686_23_gram441_run96 :=
  run_from_eq row27686Orientation.signs 32 84 0x705275327031327073a852b6b265b573b2735273b753b781874173a8b398b1a587a39873b5738173ba81b7818741a341a49032709740b7a873a8b398b19884a787a390a3a983987391738173a091ba818741a3417031a49073a8b19884a7b1a587a390a3a983b5738173a0918741a341a490914084a787a390a3a983b7838173a0918741a341a490a940b39884a7b79497a387a390a3a98398738173a091a341a490a940914087a390a3a983a091a341a49090a387938493a983a091a3415031a490a9409840914090a380a3a983a0915371a341a0415041a940984080a3a98375a154a1a471a341 box27686_23_gram441_run0_eq (run_from_eq row27686Orientation.signs 32 52 0x705275327031327073a852b6b265b573b2735273b753b781874173a8b398b1a587a39873b5738173ba81b7818741a341a49032709740b7a873a8b398b19884a787a390a3a983987391738173a091ba818741a3417031a49073a8b19884a7b1a587a390a3a983b5738173a0918741a341a490914084a787a390a3a983b7838173a0918741a341a490a940b39884a7b79497a387a390a3a98398738173a091a341a490a940914087a3 box27686_23_gram441_run32_eq (run_from_eq row27686Orientation.signs 32 20 0x705275327031327073a852b6b265b573b2735273b753b781874173a8b398b1a587a39873b5738173ba81b7818741a341a49032709740b7a873a8b398b19884a787a390a3a983987391738173a091ba818741a3417031a49073a8b19884a7b1a587a390a3a983b573 box27686_23_gram441_run64_eq (box27686_23_gram441_run96_eq)))

def box27686_23_gram441 : Tree 12 := .close 116 0x705275327031327073a852b6b265b573b2735273b753b781874173a8b398b1a587a39873b5738173ba81b7818741a341a49032709740b7a873a8b398b19884a787a390a3a983987391738173a091ba818741a3417031a49073a8b19884a7b1a587a390a3a983b5738173a0918741a341a490914084a787a390a3a983b7838173a0918741a341a490a940b39884a7b79497a387a390a3a98398738173a091a341a490a940914087a390a3a983a091a341a49090a387938493a983a091a3415031a490a9409840914090a380a3a983a0915371a341a0415041a940984080a3a98375a154a1a471a341
private theorem box27686_23_gram441_checked : box27686_23_gram441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram440_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram441_run (by decide +kernel)

private theorem box27686_23_gram442_run : box27686_23_gram440_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram440_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram440_right

private def box27686_23_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram440_right 0 0 1 7 (-107312358337154) false).map Grid.toRows)
private def box27686_23_gram442_left : Option (Grid 12) := box27686_23_gram442_leftRows.map Grid.ofRows
private theorem box27686_23_gram442_left_eq : splitChild? row27686Orientation.signs box27686_23_gram440_right 0 0 1 7 (-107312358337154) false = box27686_23_gram442_left := by decide +kernel

private def box27686_23_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram440_right 0 0 1 7 (-107312358337154) true).map Grid.toRows)
private def box27686_23_gram442_right : Option (Grid 12) := box27686_23_gram442_rightRows.map Grid.ofRows
private theorem box27686_23_gram442_right_eq : splitChild? row27686Orientation.signs box27686_23_gram440_right 0 0 1 7 (-107312358337154) true = box27686_23_gram442_right := by decide +kernel

private def box27686_23_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram442_left.bind (run row27686Orientation.signs 17 0xa793a983a973974398714371a3417341a9409740a9837143a471a371437173417031))).map Grid.toRows)
private def box27686_23_gram443_run0 : Option (Grid 12) := box27686_23_gram443_run0Rows.map Grid.ofRows
private theorem box27686_23_gram443_run0_eq : (box27686_23_gram442_left.bind (run row27686Orientation.signs 17 0xa793a983a973974398714371a3417341a9409740a9837143a471a371437173417031)) = box27686_23_gram443_run0 := by decide +kernel

private theorem box27686_23_gram443_run : box27686_23_gram442_left.bind (run row27686Orientation.signs 17 0xa793a983a973974398714371a3417341a9409740a9837143a471a371437173417031) = box27686_23_gram443_run0 :=
  box27686_23_gram443_run0_eq

def box27686_23_gram443 : Tree 12 := .close 17 0xa793a983a973974398714371a3417341a9409740a9837143a471a371437173417031
private theorem box27686_23_gram443_checked : box27686_23_gram443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram442_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram443_run (by decide +kernel)

private def box27686_23_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram442_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_23_gram444_run0 : Option (Grid 12) := box27686_23_gram444_run0Rows.map Grid.ofRows
private theorem box27686_23_gram444_run0_eq : (box27686_23_gram442_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_23_gram444_run0 := by decide +kernel

private theorem box27686_23_gram444_run : box27686_23_gram442_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_23_gram444_run0 :=
  box27686_23_gram444_run0_eq

def box27686_23_gram444 : Tree 12 := .close 3 0x714343717341
private theorem box27686_23_gram444_checked : box27686_23_gram444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram442_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram444_run (by decide +kernel)

def box27686_23_gram442 : Tree 12 := .split 0 0x0 1 7 (-107312358337154) box27686_23_gram443 box27686_23_gram444
private theorem box27686_23_gram442_checked : box27686_23_gram442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram440_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram442_run box27686_23_gram442_left_eq box27686_23_gram442_right_eq box27686_23_gram443_checked box27686_23_gram444_checked

def box27686_23_gram440 : Tree 12 := .split 24 0x9840849380919840849391738091974080a3a07390438471a041983184317031403187a39143a471a371437197417341 1 10 (127536657571931) box27686_23_gram441 box27686_23_gram442
private theorem box27686_23_gram440_checked : box27686_23_gram440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram439_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram440_run box27686_23_gram440_left_eq box27686_23_gram440_right_eq box27686_23_gram441_checked box27686_23_gram442_checked

private def box27686_23_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram439_right.bind (run row27686Orientation.signs 11 0x21732130537150314031327075a15371437173417031))).map Grid.toRows)
private def box27686_23_gram445_run0 : Option (Grid 12) := box27686_23_gram445_run0Rows.map Grid.ofRows
private theorem box27686_23_gram445_run0_eq : (box27686_23_gram439_right.bind (run row27686Orientation.signs 11 0x21732130537150314031327075a15371437173417031)) = box27686_23_gram445_run0 := by decide +kernel

private theorem box27686_23_gram445_run : box27686_23_gram439_right.bind (run row27686Orientation.signs 11 0x21732130537150314031327075a15371437173417031) = box27686_23_gram445_run0 :=
  box27686_23_gram445_run0_eq

private def box27686_23_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram445_run0 0 0 1 10 (127536657571931) false).map Grid.toRows)
private def box27686_23_gram445_left : Option (Grid 12) := box27686_23_gram445_leftRows.map Grid.ofRows
private theorem box27686_23_gram445_left_eq : splitChild? row27686Orientation.signs box27686_23_gram445_run0 0 0 1 10 (127536657571931) false = box27686_23_gram445_left := by decide +kernel

private def box27686_23_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram445_run0 0 0 1 10 (127536657571931) true).map Grid.toRows)
private def box27686_23_gram445_right : Option (Grid 12) := box27686_23_gram445_rightRows.map Grid.ofRows
private theorem box27686_23_gram445_right_eq : splitChild? row27686Orientation.signs box27686_23_gram445_run0 0 0 1 10 (127536657571931) true = box27686_23_gram445_right := by decide +kernel

private def box27686_23_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram445_left.bind (run row27686Orientation.signs 32 0x527321732130321021732130321021732130321021732130321021732130321021732130321021732130321021732130321021732130321087a375a32173a341a04121303210217375a1a47121303210))).map Grid.toRows)
private def box27686_23_gram446_run0 : Option (Grid 12) := box27686_23_gram446_run0Rows.map Grid.ofRows
private theorem box27686_23_gram446_run0_eq : (box27686_23_gram445_left.bind (run row27686Orientation.signs 32 0x527321732130321021732130321021732130321021732130321021732130321021732130321021732130321021732130321021732130321087a375a32173a341a04121303210217375a1a47121303210)) = box27686_23_gram446_run0 := by decide +kernel

private def box27686_23_gram446_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram446_run0.bind (run row27686Orientation.signs 8 0x52732173213032102173213032102173))).map Grid.toRows)
private def box27686_23_gram446_run32 : Option (Grid 12) := box27686_23_gram446_run32Rows.map Grid.ofRows
private theorem box27686_23_gram446_run32_eq : (box27686_23_gram446_run0.bind (run row27686Orientation.signs 8 0x52732173213032102173213032102173)) = box27686_23_gram446_run32 := by decide +kernel

private theorem box27686_23_gram446_run : box27686_23_gram445_left.bind (run row27686Orientation.signs 40 0x527321732130321021732130321021732130321021732130321021732130321021732130321021732130321021732130321021732130321087a375a32173a341a04121303210217375a1a47121303210) = box27686_23_gram446_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x527321732130321021732130321021732130321021732130321021732130321021732130321021732130321021732130321021732130321087a375a32173a341a04121303210217375a1a47121303210 box27686_23_gram446_run0_eq (box27686_23_gram446_run32_eq)

private def box27686_23_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram446_run32 0 0 1 7 (-87674137487290) false).map Grid.toRows)
private def box27686_23_gram446_left : Option (Grid 12) := box27686_23_gram446_leftRows.map Grid.ofRows
private theorem box27686_23_gram446_left_eq : splitChild? row27686Orientation.signs box27686_23_gram446_run32 0 0 1 7 (-87674137487290) false = box27686_23_gram446_left := by decide +kernel

private def box27686_23_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram446_run32 0 0 1 7 (-87674137487290) true).map Grid.toRows)
private def box27686_23_gram446_right : Option (Grid 12) := box27686_23_gram446_rightRows.map Grid.ofRows
private theorem box27686_23_gram446_right_eq : splitChild? row27686Orientation.signs box27686_23_gram446_run32 0 0 1 7 (-87674137487290) true = box27686_23_gram446_right := by decide +kernel

private def box27686_23_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram446_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_23_gram447_run0 : Option (Grid 12) := box27686_23_gram447_run0Rows.map Grid.ofRows
private theorem box27686_23_gram447_run0_eq : (box27686_23_gram446_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_23_gram447_run0 := by decide +kernel

private theorem box27686_23_gram447_run : box27686_23_gram446_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_23_gram447_run0 :=
  box27686_23_gram447_run0_eq

def box27686_23_gram447 : Tree 12 := .close 2 0x31744371
private theorem box27686_23_gram447_checked : box27686_23_gram447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram446_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram447_run (by decide +kernel)

private def box27686_23_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram446_right.bind (run row27686Orientation.signs 32 0x70527532502121303210529696a5a67592a3a6939573a273927352732173a653635276329571504197319650a9409740914021309610321061a5a98352732173a65390436352605254715371a04150419731703150314031984021306320321075a380a3849352732173a07380739853954391439043605287a175a154a18571a471a371537143717341703121303210))).map Grid.toRows)
private def box27686_23_gram448_run0 : Option (Grid 12) := box27686_23_gram448_run0Rows.map Grid.ofRows
private theorem box27686_23_gram448_run0_eq : (box27686_23_gram446_right.bind (run row27686Orientation.signs 32 0x70527532502121303210529696a5a67592a3a6939573a273927352732173a653635276329571504197319650a9409740914021309610321061a5a98352732173a65390436352605254715371a04150419731703150314031984021306320321075a380a3849352732173a07380739853954391439043605287a175a154a18571a471a371537143717341703121303210)) = box27686_23_gram448_run0 := by decide +kernel

private def box27686_23_gram448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram448_run0.bind (run row27686Orientation.signs 32 0x70527532502121303210529696a5a67592a3a6939573a273927352732173a653635276329571504197319650a9409740914021309610321061a5a98352732173a65390436352605254715371a0415041))).map Grid.toRows)
private def box27686_23_gram448_run32 : Option (Grid 12) := box27686_23_gram448_run32Rows.map Grid.ofRows
private theorem box27686_23_gram448_run32_eq : (box27686_23_gram448_run0.bind (run row27686Orientation.signs 32 0x70527532502121303210529696a5a67592a3a6939573a273927352732173a653635276329571504197319650a9409740914021309610321061a5a98352732173a65390436352605254715371a0415041)) = box27686_23_gram448_run32 := by decide +kernel

private def box27686_23_gram448_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram448_run32.bind (run row27686Orientation.signs 8 0x70527532502121303210529696a5a675))).map Grid.toRows)
private def box27686_23_gram448_run64 : Option (Grid 12) := box27686_23_gram448_run64Rows.map Grid.ofRows
private theorem box27686_23_gram448_run64_eq : (box27686_23_gram448_run32.bind (run row27686Orientation.signs 8 0x70527532502121303210529696a5a675)) = box27686_23_gram448_run64 := by decide +kernel

private theorem box27686_23_gram448_run : box27686_23_gram446_right.bind (run row27686Orientation.signs 72 0x70527532502121303210529696a5a67592a3a6939573a273927352732173a653635276329571504197319650a9409740914021309610321061a5a98352732173a65390436352605254715371a04150419731703150314031984021306320321075a380a3849352732173a07380739853954391439043605287a175a154a18571a471a371537143717341703121303210) = box27686_23_gram448_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x70527532502121303210529696a5a67592a3a6939573a273927352732173a653635276329571504197319650a9409740914021309610321061a5a98352732173a65390436352605254715371a04150419731703150314031984021306320321075a380a3849352732173a07380739853954391439043605287a175a154a18571a471a371537143717341703121303210 box27686_23_gram448_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x70527532502121303210529696a5a67592a3a6939573a273927352732173a653635276329571504197319650a9409740914021309610321061a5a98352732173a65390436352605254715371a0415041 box27686_23_gram448_run32_eq (box27686_23_gram448_run64_eq))

def box27686_23_gram448 : Tree 12 := .close 72 0x70527532502121303210529696a5a67592a3a6939573a273927352732173a653635276329571504197319650a9409740914021309610321061a5a98352732173a65390436352605254715371a04150419731703150314031984021306320321075a380a3849352732173a07380739853954391439043605287a175a154a18571a471a371537143717341703121303210
private theorem box27686_23_gram448_checked : box27686_23_gram448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram446_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram448_run (by decide +kernel)

def box27686_23_gram446 : Tree 12 := .split 40 0x527321732130321021732130321021732130321021732130321021732130321021732130321021732130321021732130321021732130321087a375a32173a341a04121303210217375a1a47121303210 1 7 (-87674137487290) box27686_23_gram447 box27686_23_gram448
private theorem box27686_23_gram446_checked : box27686_23_gram446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram445_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram446_run box27686_23_gram446_left_eq box27686_23_gram446_right_eq box27686_23_gram447_checked box27686_23_gram448_checked

private def box27686_23_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram445_right.bind (run row27686Orientation.signs 15 0x21732130321021306320321021736052213032105273217375a121303210))).map Grid.toRows)
private def box27686_23_gram449_run0 : Option (Grid 12) := box27686_23_gram449_run0Rows.map Grid.ofRows
private theorem box27686_23_gram449_run0_eq : (box27686_23_gram445_right.bind (run row27686Orientation.signs 15 0x21732130321021306320321021736052213032105273217375a121303210)) = box27686_23_gram449_run0 := by decide +kernel

private theorem box27686_23_gram449_run : box27686_23_gram445_right.bind (run row27686Orientation.signs 15 0x21732130321021306320321021736052213032105273217375a121303210) = box27686_23_gram449_run0 :=
  box27686_23_gram449_run0_eq

private def box27686_23_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram449_run0 0 0 1 7 (-87674137487290) false).map Grid.toRows)
private def box27686_23_gram449_left : Option (Grid 12) := box27686_23_gram449_leftRows.map Grid.ofRows
private theorem box27686_23_gram449_left_eq : splitChild? row27686Orientation.signs box27686_23_gram449_run0 0 0 1 7 (-87674137487290) false = box27686_23_gram449_left := by decide +kernel

private def box27686_23_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram449_run0 0 0 1 7 (-87674137487290) true).map Grid.toRows)
private def box27686_23_gram449_right : Option (Grid 12) := box27686_23_gram449_rightRows.map Grid.ofRows
private theorem box27686_23_gram449_right_eq : splitChild? row27686Orientation.signs box27686_23_gram449_run0 0 0 1 7 (-87674137487290) true = box27686_23_gram449_right := by decide +kernel

private def box27686_23_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram449_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_23_gram450_run0 : Option (Grid 12) := box27686_23_gram450_run0Rows.map Grid.ofRows
private theorem box27686_23_gram450_run0_eq : (box27686_23_gram449_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_23_gram450_run0 := by decide +kernel

private theorem box27686_23_gram450_run : box27686_23_gram449_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_23_gram450_run0 :=
  box27686_23_gram450_run0_eq

def box27686_23_gram450 : Tree 12 := .close 2 0x31744371
private theorem box27686_23_gram450_checked : box27686_23_gram450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram449_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram450_run (by decide +kernel)

private def box27686_23_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram449_right.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a6939573a2739273a653635263219650a940974096103210957352732173904361526052a041504197317031503140312130321052732173a073914375a154a1a471a37153714371734121303210))).map Grid.toRows)
private def box27686_23_gram451_run0 : Option (Grid 12) := box27686_23_gram451_run0Rows.map Grid.ofRows
private theorem box27686_23_gram451_run0_eq : (box27686_23_gram449_right.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a6939573a2739273a653635263219650a940974096103210957352732173904361526052a041504197317031503140312130321052732173a073914375a154a1a471a37153714371734121303210)) = box27686_23_gram451_run0 := by decide +kernel

private def box27686_23_gram451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram451_run0.bind (run row27686Orientation.signs 11 0x529696a5a67592a3a6939573a2739273a65363526321))).map Grid.toRows)
private def box27686_23_gram451_run32 : Option (Grid 12) := box27686_23_gram451_run32Rows.map Grid.ofRows
private theorem box27686_23_gram451_run32_eq : (box27686_23_gram451_run0.bind (run row27686Orientation.signs 11 0x529696a5a67592a3a6939573a2739273a65363526321)) = box27686_23_gram451_run32 := by decide +kernel

private theorem box27686_23_gram451_run : box27686_23_gram449_right.bind (run row27686Orientation.signs 43 0x529696a5a67592a3a6939573a2739273a653635263219650a940974096103210957352732173904361526052a041504197317031503140312130321052732173a073914375a154a1a471a37153714371734121303210) = box27686_23_gram451_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x529696a5a67592a3a6939573a2739273a653635263219650a940974096103210957352732173904361526052a041504197317031503140312130321052732173a073914375a154a1a471a37153714371734121303210 box27686_23_gram451_run0_eq (box27686_23_gram451_run32_eq)

def box27686_23_gram451 : Tree 12 := .close 43 0x529696a5a67592a3a6939573a2739273a653635263219650a940974096103210957352732173904361526052a041504197317031503140312130321052732173a073914375a154a1a471a37153714371734121303210
private theorem box27686_23_gram451_checked : box27686_23_gram451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram449_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram451_run (by decide +kernel)

def box27686_23_gram449 : Tree 12 := .split 15 0x21732130321021306320321021736052213032105273217375a121303210 1 7 (-87674137487290) box27686_23_gram450 box27686_23_gram451
private theorem box27686_23_gram449_checked : box27686_23_gram449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram445_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram449_run box27686_23_gram449_left_eq box27686_23_gram449_right_eq box27686_23_gram450_checked box27686_23_gram451_checked

def box27686_23_gram445 : Tree 12 := .split 11 0x21732130537150314031327075a15371437173417031 1 10 (127536657571931) box27686_23_gram446 box27686_23_gram449
private theorem box27686_23_gram445_checked : box27686_23_gram445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram439_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram445_run box27686_23_gram445_left_eq box27686_23_gram445_right_eq box27686_23_gram446_checked box27686_23_gram449_checked

def box27686_23_gram439 : Tree 12 := .split 0 0x0 1 7 (-97493247912222) box27686_23_gram440 box27686_23_gram445
private theorem box27686_23_gram439_checked : box27686_23_gram439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram438_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram439_run box27686_23_gram439_left_eq box27686_23_gram439_right_eq box27686_23_gram440_checked box27686_23_gram445_checked

private theorem box27686_23_gram452_run : box27686_23_gram438_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram438_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram438_right

private def box27686_23_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram438_right 0 0 1 7 (-97493247912222) false).map Grid.toRows)
private def box27686_23_gram452_left : Option (Grid 12) := box27686_23_gram452_leftRows.map Grid.ofRows
private theorem box27686_23_gram452_left_eq : splitChild? row27686Orientation.signs box27686_23_gram438_right 0 0 1 7 (-97493247912222) false = box27686_23_gram452_left := by decide +kernel

private def box27686_23_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram438_right 0 0 1 7 (-97493247912222) true).map Grid.toRows)
private def box27686_23_gram452_right : Option (Grid 12) := box27686_23_gram452_rightRows.map Grid.ofRows
private theorem box27686_23_gram452_right_eq : splitChild? row27686Orientation.signs box27686_23_gram438_right 0 0 1 7 (-97493247912222) true = box27686_23_gram452_right := by decide +kernel

private def box27686_23_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram452_left.bind (run row27686Orientation.signs 18 0x87939840974080a384938471a041983184317031403187a39143a471a371437197417341))).map Grid.toRows)
private def box27686_23_gram453_run0 : Option (Grid 12) := box27686_23_gram453_run0Rows.map Grid.ofRows
private theorem box27686_23_gram453_run0_eq : (box27686_23_gram452_left.bind (run row27686Orientation.signs 18 0x87939840974080a384938471a041983184317031403187a39143a471a371437197417341)) = box27686_23_gram453_run0 := by decide +kernel

private theorem box27686_23_gram453_run : box27686_23_gram452_left.bind (run row27686Orientation.signs 18 0x87939840974080a384938471a041983184317031403187a39143a471a371437197417341) = box27686_23_gram453_run0 :=
  box27686_23_gram453_run0_eq

private def box27686_23_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram453_run0 0 0 1 10 (148347035191625) false).map Grid.toRows)
private def box27686_23_gram453_left : Option (Grid 12) := box27686_23_gram453_leftRows.map Grid.ofRows
private theorem box27686_23_gram453_left_eq : splitChild? row27686Orientation.signs box27686_23_gram453_run0 0 0 1 10 (148347035191625) false = box27686_23_gram453_left := by decide +kernel

private def box27686_23_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram453_run0 0 0 1 10 (148347035191625) true).map Grid.toRows)
private def box27686_23_gram453_right : Option (Grid 12) := box27686_23_gram453_rightRows.map Grid.ofRows
private theorem box27686_23_gram453_right_eq : splitChild? row27686Orientation.signs box27686_23_gram453_run0 0 0 1 10 (148347035191625) true = box27686_23_gram453_right := by decide +kernel

private def box27686_23_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram453_left.bind (run row27686Orientation.signs 1 0x9140))).map Grid.toRows)
private def box27686_23_gram454_run0 : Option (Grid 12) := box27686_23_gram454_run0Rows.map Grid.ofRows
private theorem box27686_23_gram454_run0_eq : (box27686_23_gram453_left.bind (run row27686Orientation.signs 1 0x9140)) = box27686_23_gram454_run0 := by decide +kernel

private theorem box27686_23_gram454_run : box27686_23_gram453_left.bind (run row27686Orientation.signs 1 0x9140) = box27686_23_gram454_run0 :=
  box27686_23_gram454_run0_eq

private def box27686_23_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram454_run0 0 0 1 7 (-107312358337154) false).map Grid.toRows)
private def box27686_23_gram454_left : Option (Grid 12) := box27686_23_gram454_leftRows.map Grid.ofRows
private theorem box27686_23_gram454_left_eq : splitChild? row27686Orientation.signs box27686_23_gram454_run0 0 0 1 7 (-107312358337154) false = box27686_23_gram454_left := by decide +kernel

private def box27686_23_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram454_run0 0 0 1 7 (-107312358337154) true).map Grid.toRows)
private def box27686_23_gram454_right : Option (Grid 12) := box27686_23_gram454_rightRows.map Grid.ofRows
private theorem box27686_23_gram454_right_eq : splitChild? row27686Orientation.signs box27686_23_gram454_run0 0 0 1 7 (-107312358337154) true = box27686_23_gram454_right := by decide +kernel

private def box27686_23_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram454_left.bind (run row27686Orientation.signs 28 0x85b995b885a484939873b57395738573974375a18571a4715471537143719740b398b79487a3b7839873714375a1a3714371734197317031))).map Grid.toRows)
private def box27686_23_gram455_run0 : Option (Grid 12) := box27686_23_gram455_run0Rows.map Grid.ofRows
private theorem box27686_23_gram455_run0_eq : (box27686_23_gram454_left.bind (run row27686Orientation.signs 28 0x85b995b885a484939873b57395738573974375a18571a4715471537143719740b398b79487a3b7839873714375a1a3714371734197317031)) = box27686_23_gram455_run0 := by decide +kernel

private theorem box27686_23_gram455_run : box27686_23_gram454_left.bind (run row27686Orientation.signs 28 0x85b995b885a484939873b57395738573974375a18571a4715471537143719740b398b79487a3b7839873714375a1a3714371734197317031) = box27686_23_gram455_run0 :=
  box27686_23_gram455_run0_eq

def box27686_23_gram455 : Tree 12 := .close 28 0x85b995b885a484939873b57395738573974375a18571a4715471537143719740b398b79487a3b7839873714375a1a3714371734197317031
private theorem box27686_23_gram455_checked : box27686_23_gram455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram454_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram455_run (by decide +kernel)

private def box27686_23_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram454_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_23_gram456_run0 : Option (Grid 12) := box27686_23_gram456_run0Rows.map Grid.ofRows
private theorem box27686_23_gram456_run0_eq : (box27686_23_gram454_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_23_gram456_run0 := by decide +kernel

private theorem box27686_23_gram456_run : box27686_23_gram454_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_23_gram456_run0 :=
  box27686_23_gram456_run0_eq

def box27686_23_gram456 : Tree 12 := .close 3 0x714343717341
private theorem box27686_23_gram456_checked : box27686_23_gram456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram454_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram456_run (by decide +kernel)

def box27686_23_gram454 : Tree 12 := .split 1 0x9140 1 7 (-107312358337154) box27686_23_gram455 box27686_23_gram456
private theorem box27686_23_gram454_checked : box27686_23_gram454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram453_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram454_run box27686_23_gram454_left_eq box27686_23_gram454_right_eq box27686_23_gram455_checked box27686_23_gram456_checked

private def box27686_23_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram453_right.bind (run row27686Orientation.signs 1 0x9140))).map Grid.toRows)
private def box27686_23_gram457_run0 : Option (Grid 12) := box27686_23_gram457_run0Rows.map Grid.ofRows
private theorem box27686_23_gram457_run0_eq : (box27686_23_gram453_right.bind (run row27686Orientation.signs 1 0x9140)) = box27686_23_gram457_run0 := by decide +kernel

private theorem box27686_23_gram457_run : box27686_23_gram453_right.bind (run row27686Orientation.signs 1 0x9140) = box27686_23_gram457_run0 :=
  box27686_23_gram457_run0_eq

private def box27686_23_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram457_run0 0 0 1 7 (-107312358337154) false).map Grid.toRows)
private def box27686_23_gram457_left : Option (Grid 12) := box27686_23_gram457_leftRows.map Grid.ofRows
private theorem box27686_23_gram457_left_eq : splitChild? row27686Orientation.signs box27686_23_gram457_run0 0 0 1 7 (-107312358337154) false = box27686_23_gram457_left := by decide +kernel

private def box27686_23_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram457_run0 0 0 1 7 (-107312358337154) true).map Grid.toRows)
private def box27686_23_gram457_right : Option (Grid 12) := box27686_23_gram457_rightRows.map Grid.ofRows
private theorem box27686_23_gram457_right_eq : splitChild? row27686Orientation.signs box27686_23_gram457_run0 0 0 1 7 (-107312358337154) true = box27686_23_gram457_right := by decide +kernel

private def box27686_23_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram457_left.bind (run row27686Orientation.signs 27 0x95b8b5989873b57395738573974375a185715371437173419740b398b79487a375a38793b78398737143a37153714371734197317031))).map Grid.toRows)
private def box27686_23_gram458_run0 : Option (Grid 12) := box27686_23_gram458_run0Rows.map Grid.ofRows
private theorem box27686_23_gram458_run0_eq : (box27686_23_gram457_left.bind (run row27686Orientation.signs 27 0x95b8b5989873b57395738573974375a185715371437173419740b398b79487a375a38793b78398737143a37153714371734197317031)) = box27686_23_gram458_run0 := by decide +kernel

private theorem box27686_23_gram458_run : box27686_23_gram457_left.bind (run row27686Orientation.signs 27 0x95b8b5989873b57395738573974375a185715371437173419740b398b79487a375a38793b78398737143a37153714371734197317031) = box27686_23_gram458_run0 :=
  box27686_23_gram458_run0_eq

def box27686_23_gram458 : Tree 12 := .close 27 0x95b8b5989873b57395738573974375a185715371437173419740b398b79487a375a38793b78398737143a37153714371734197317031
private theorem box27686_23_gram458_checked : box27686_23_gram458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram457_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram458_run (by decide +kernel)

private def box27686_23_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram457_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_23_gram459_run0 : Option (Grid 12) := box27686_23_gram459_run0Rows.map Grid.ofRows
private theorem box27686_23_gram459_run0_eq : (box27686_23_gram457_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_23_gram459_run0 := by decide +kernel

private theorem box27686_23_gram459_run : box27686_23_gram457_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_23_gram459_run0 :=
  box27686_23_gram459_run0_eq

def box27686_23_gram459 : Tree 12 := .close 3 0x714343717341
private theorem box27686_23_gram459_checked : box27686_23_gram459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram457_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram459_run (by decide +kernel)

def box27686_23_gram457 : Tree 12 := .split 1 0x9140 1 7 (-107312358337154) box27686_23_gram458 box27686_23_gram459
private theorem box27686_23_gram457_checked : box27686_23_gram457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram453_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram457_run box27686_23_gram457_left_eq box27686_23_gram457_right_eq box27686_23_gram458_checked box27686_23_gram459_checked

def box27686_23_gram453 : Tree 12 := .split 18 0x87939840974080a384938471a041983184317031403187a39143a471a371437197417341 1 10 (148347035191625) box27686_23_gram454 box27686_23_gram457
private theorem box27686_23_gram453_checked : box27686_23_gram453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram452_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram453_run box27686_23_gram453_left_eq box27686_23_gram453_right_eq box27686_23_gram454_checked box27686_23_gram457_checked

private def box27686_23_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram452_right.bind (run row27686Orientation.signs 20 0x6320605252733210217321303210217332102173213050314031327075a1a3715371437173417031))).map Grid.toRows)
private def box27686_23_gram460_run0 : Option (Grid 12) := box27686_23_gram460_run0Rows.map Grid.ofRows
private theorem box27686_23_gram460_run0_eq : (box27686_23_gram452_right.bind (run row27686Orientation.signs 20 0x6320605252733210217321303210217332102173213050314031327075a1a3715371437173417031)) = box27686_23_gram460_run0 := by decide +kernel

private theorem box27686_23_gram460_run : box27686_23_gram452_right.bind (run row27686Orientation.signs 20 0x6320605252733210217321303210217332102173213050314031327075a1a3715371437173417031) = box27686_23_gram460_run0 :=
  box27686_23_gram460_run0_eq

private def box27686_23_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram460_run0 0 0 1 10 (148347035191625) false).map Grid.toRows)
private def box27686_23_gram460_left : Option (Grid 12) := box27686_23_gram460_leftRows.map Grid.ofRows
private theorem box27686_23_gram460_left_eq : splitChild? row27686Orientation.signs box27686_23_gram460_run0 0 0 1 10 (148347035191625) false = box27686_23_gram460_left := by decide +kernel

private def box27686_23_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram460_run0 0 0 1 10 (148347035191625) true).map Grid.toRows)
private def box27686_23_gram460_right : Option (Grid 12) := box27686_23_gram460_rightRows.map Grid.ofRows
private theorem box27686_23_gram460_right_eq : splitChild? row27686Orientation.signs box27686_23_gram460_run0 0 0 1 10 (148347035191625) true = box27686_23_gram460_right := by decide +kernel

private def box27686_23_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram460_left.bind (run row27686Orientation.signs 9 0x21739140213032102173213032102173a031))).map Grid.toRows)
private def box27686_23_gram461_run0 : Option (Grid 12) := box27686_23_gram461_run0Rows.map Grid.ofRows
private theorem box27686_23_gram461_run0_eq : (box27686_23_gram460_left.bind (run row27686Orientation.signs 9 0x21739140213032102173213032102173a031)) = box27686_23_gram461_run0 := by decide +kernel

private theorem box27686_23_gram461_run : box27686_23_gram460_left.bind (run row27686Orientation.signs 9 0x21739140213032102173213032102173a031) = box27686_23_gram461_run0 :=
  box27686_23_gram461_run0_eq

private def box27686_23_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram461_run0 0 0 1 7 (-87674137487290) false).map Grid.toRows)
private def box27686_23_gram461_left : Option (Grid 12) := box27686_23_gram461_leftRows.map Grid.ofRows
private theorem box27686_23_gram461_left_eq : splitChild? row27686Orientation.signs box27686_23_gram461_run0 0 0 1 7 (-87674137487290) false = box27686_23_gram461_left := by decide +kernel

private def box27686_23_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram461_run0 0 0 1 7 (-87674137487290) true).map Grid.toRows)
private def box27686_23_gram461_right : Option (Grid 12) := box27686_23_gram461_rightRows.map Grid.ofRows
private theorem box27686_23_gram461_right_eq : splitChild? row27686Orientation.signs box27686_23_gram461_run0 0 0 1 7 (-87674137487290) true = box27686_23_gram461_right := by decide +kernel

private def box27686_23_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram461_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_23_gram462_run0 : Option (Grid 12) := box27686_23_gram462_run0Rows.map Grid.ofRows
private theorem box27686_23_gram462_run0_eq : (box27686_23_gram461_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_23_gram462_run0 := by decide +kernel

private theorem box27686_23_gram462_run : box27686_23_gram461_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_23_gram462_run0 :=
  box27686_23_gram462_run0_eq

def box27686_23_gram462 : Tree 12 := .close 2 0x31744371
private theorem box27686_23_gram462_checked : box27686_23_gram462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram461_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram462_run (by decide +kernel)

private def box27686_23_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram461_right.bind (run row27686Orientation.signs 32 0x9174915454939753956296529571973197409140961061a592a39573a27392735273a65390436352605254717031403132a0a940974075a3a2735273a0739143904375a1a471a371537143719741734170313210))).map Grid.toRows)
private def box27686_23_gram463_run0 : Option (Grid 12) := box27686_23_gram463_run0Rows.map Grid.ofRows
private theorem box27686_23_gram463_run0_eq : (box27686_23_gram461_right.bind (run row27686Orientation.signs 32 0x9174915454939753956296529571973197409140961061a592a39573a27392735273a65390436352605254717031403132a0a940974075a3a2735273a0739143904375a1a471a371537143719741734170313210)) = box27686_23_gram463_run0 := by decide +kernel

private def box27686_23_gram463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram463_run0.bind (run row27686Orientation.signs 10 0x9174915454939753956296529571973197409140))).map Grid.toRows)
private def box27686_23_gram463_run32 : Option (Grid 12) := box27686_23_gram463_run32Rows.map Grid.ofRows
private theorem box27686_23_gram463_run32_eq : (box27686_23_gram463_run0.bind (run row27686Orientation.signs 10 0x9174915454939753956296529571973197409140)) = box27686_23_gram463_run32 := by decide +kernel

private theorem box27686_23_gram463_run : box27686_23_gram461_right.bind (run row27686Orientation.signs 42 0x9174915454939753956296529571973197409140961061a592a39573a27392735273a65390436352605254717031403132a0a940974075a3a2735273a0739143904375a1a471a371537143719741734170313210) = box27686_23_gram463_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x9174915454939753956296529571973197409140961061a592a39573a27392735273a65390436352605254717031403132a0a940974075a3a2735273a0739143904375a1a471a371537143719741734170313210 box27686_23_gram463_run0_eq (box27686_23_gram463_run32_eq)

def box27686_23_gram463 : Tree 12 := .close 42 0x9174915454939753956296529571973197409140961061a592a39573a27392735273a65390436352605254717031403132a0a940974075a3a2735273a0739143904375a1a471a371537143719741734170313210
private theorem box27686_23_gram463_checked : box27686_23_gram463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram461_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram463_run (by decide +kernel)

def box27686_23_gram461 : Tree 12 := .split 9 0x21739140213032102173213032102173a031 1 7 (-87674137487290) box27686_23_gram462 box27686_23_gram463
private theorem box27686_23_gram461_checked : box27686_23_gram461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram460_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram461_run box27686_23_gram461_left_eq box27686_23_gram461_right_eq box27686_23_gram462_checked box27686_23_gram463_checked

private def box27686_23_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram460_right.bind (run row27686Orientation.signs 4 0x71434371734171a3))).map Grid.toRows)
private def box27686_23_gram464_run0 : Option (Grid 12) := box27686_23_gram464_run0Rows.map Grid.ofRows
private theorem box27686_23_gram464_run0_eq : (box27686_23_gram460_right.bind (run row27686Orientation.signs 4 0x71434371734171a3)) = box27686_23_gram464_run0 := by decide +kernel

private theorem box27686_23_gram464_run : box27686_23_gram460_right.bind (run row27686Orientation.signs 4 0x71434371734171a3) = box27686_23_gram464_run0 :=
  box27686_23_gram464_run0_eq

def box27686_23_gram464 : Tree 12 := .close 4 0x71434371734171a3
private theorem box27686_23_gram464_checked : box27686_23_gram464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram460_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram464_run (by decide +kernel)

def box27686_23_gram460 : Tree 12 := .split 20 0x6320605252733210217321303210217332102173213050314031327075a1a3715371437173417031 1 10 (148347035191625) box27686_23_gram461 box27686_23_gram464
private theorem box27686_23_gram460_checked : box27686_23_gram460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram452_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram460_run box27686_23_gram460_left_eq box27686_23_gram460_right_eq box27686_23_gram461_checked box27686_23_gram464_checked

def box27686_23_gram452 : Tree 12 := .split 0 0x0 1 7 (-97493247912222) box27686_23_gram453 box27686_23_gram460
private theorem box27686_23_gram452_checked : box27686_23_gram452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram438_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram452_run box27686_23_gram452_left_eq box27686_23_gram452_right_eq box27686_23_gram453_checked box27686_23_gram460_checked

def box27686_23_gram438 : Tree 12 := .split 8 0x9143437195417341437575a154a1a471 1 10 (137941846381778) box27686_23_gram439 box27686_23_gram452
theorem box27686_23_gram438_checked : box27686_23_gram438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram437_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram438_run box27686_23_gram438_left_eq box27686_23_gram438_right_eq box27686_23_gram439_checked box27686_23_gram452_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
