module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box05.Bounds

/-! # Gram checks for row 30300 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_5_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram78_right.bind (run row30300Orientation.signs 2 0xb465a654))).map Grid.toRows)
private def box30300_5_gram104_run0 : Option (Grid 12) := box30300_5_gram104_run0Rows.map Grid.ofRows
private theorem box30300_5_gram104_run0_eq : (box30300_5_gram78_right.bind (run row30300Orientation.signs 2 0xb465a654)) = box30300_5_gram104_run0 := by decide +kernel

private theorem box30300_5_gram104_run : box30300_5_gram78_right.bind (run row30300Orientation.signs 2 0xb465a654) = box30300_5_gram104_run0 :=
  box30300_5_gram104_run0_eq

private def box30300_5_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram104_run0 0 0 5 6 (104544302561270) false).map Grid.toRows)
private def box30300_5_gram104_left : Option (Grid 12) := box30300_5_gram104_leftRows.map Grid.ofRows
private theorem box30300_5_gram104_left_eq : splitChild? row30300Orientation.signs box30300_5_gram104_run0 0 0 5 6 (104544302561270) false = box30300_5_gram104_left := by decide +kernel

private def box30300_5_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram104_run0 0 0 5 6 (104544302561270) true).map Grid.toRows)
private def box30300_5_gram104_right : Option (Grid 12) := box30300_5_gram104_rightRows.map Grid.ofRows
private theorem box30300_5_gram104_right_eq : splitChild? row30300Orientation.signs box30300_5_gram104_run0 0 0 5 6 (104544302561270) true = box30300_5_gram104_right := by decide +kernel

private def box30300_5_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram104_left.bind (run row30300Orientation.signs 10 0x2184b298819681958265b1948564965491545486))).map Grid.toRows)
private def box30300_5_gram105_run0 : Option (Grid 12) := box30300_5_gram105_run0Rows.map Grid.ofRows
private theorem box30300_5_gram105_run0_eq : (box30300_5_gram104_left.bind (run row30300Orientation.signs 10 0x2184b298819681958265b1948564965491545486)) = box30300_5_gram105_run0 := by decide +kernel

private theorem box30300_5_gram105_run : box30300_5_gram104_left.bind (run row30300Orientation.signs 10 0x2184b298819681958265b1948564965491545486) = box30300_5_gram105_run0 :=
  box30300_5_gram105_run0_eq

private def box30300_5_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram105_run0 0 0 5 6 (91245236941926) false).map Grid.toRows)
private def box30300_5_gram105_left : Option (Grid 12) := box30300_5_gram105_leftRows.map Grid.ofRows
private theorem box30300_5_gram105_left_eq : splitChild? row30300Orientation.signs box30300_5_gram105_run0 0 0 5 6 (91245236941926) false = box30300_5_gram105_left := by decide +kernel

private def box30300_5_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram105_run0 0 0 5 6 (91245236941926) true).map Grid.toRows)
private def box30300_5_gram105_right : Option (Grid 12) := box30300_5_gram105_rightRows.map Grid.ofRows
private theorem box30300_5_gram105_right_eq : splitChild? row30300Orientation.signs box30300_5_gram105_run0 0 0 5 6 (91245236941926) true = box30300_5_gram105_right := by decide +kernel

private def box30300_5_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram105_left.bind (run row30300Orientation.signs 32 0x75ba539897b5746575a4a942a6b1ba619361314031207465a265216575a46184a6b14051746575a493b8b59842b6819681957465b26575a4b194856496549154b3613120b59854867465b1652165))).map Grid.toRows)
private def box30300_5_gram106_run0 : Option (Grid 12) := box30300_5_gram106_run0Rows.map Grid.ofRows
private theorem box30300_5_gram106_run0_eq : (box30300_5_gram105_left.bind (run row30300Orientation.signs 32 0x75ba539897b5746575a4a942a6b1ba619361314031207465a265216575a46184a6b14051746575a493b8b59842b6819681957465b26575a4b194856496549154b3613120b59854867465b1652165)) = box30300_5_gram106_run0 := by decide +kernel

private def box30300_5_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram106_run0.bind (run row30300Orientation.signs 7 0x75ba539897b5746575a4a942a6b1))).map Grid.toRows)
private def box30300_5_gram106_run32 : Option (Grid 12) := box30300_5_gram106_run32Rows.map Grid.ofRows
private theorem box30300_5_gram106_run32_eq : (box30300_5_gram106_run0.bind (run row30300Orientation.signs 7 0x75ba539897b5746575a4a942a6b1)) = box30300_5_gram106_run32 := by decide +kernel

private theorem box30300_5_gram106_run : box30300_5_gram105_left.bind (run row30300Orientation.signs 39 0x75ba539897b5746575a4a942a6b1ba619361314031207465a265216575a46184a6b14051746575a493b8b59842b6819681957465b26575a4b194856496549154b3613120b59854867465b1652165) = box30300_5_gram106_run32 :=
  run_from_eq row30300Orientation.signs 32 7 0x75ba539897b5746575a4a942a6b1ba619361314031207465a265216575a46184a6b14051746575a493b8b59842b6819681957465b26575a4b194856496549154b3613120b59854867465b1652165 box30300_5_gram106_run0_eq (box30300_5_gram106_run32_eq)

private def box30300_5_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram106_run32 0 0 4 5 (122207307602309) false).map Grid.toRows)
private def box30300_5_gram106_left : Option (Grid 12) := box30300_5_gram106_leftRows.map Grid.ofRows
private theorem box30300_5_gram106_left_eq : splitChild? row30300Orientation.signs box30300_5_gram106_run32 0 0 4 5 (122207307602309) false = box30300_5_gram106_left := by decide +kernel

private def box30300_5_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram106_run32 0 0 4 5 (122207307602309) true).map Grid.toRows)
private def box30300_5_gram106_right : Option (Grid 12) := box30300_5_gram106_rightRows.map Grid.ofRows
private theorem box30300_5_gram106_right_eq : splitChild? row30300Orientation.signs box30300_5_gram106_run32 0 0 4 5 (122207307602309) true = box30300_5_gram106_right := by decide +kernel

private def box30300_5_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram106_left.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a7b385a365219497635362973276a193619251321063a893b7b3a73196719572a421945342a6b19761b361a361925142517130312075ba74b963a893b731967096b376a1957195b385b165216561946184a95470636052a942534290425042a6b176a1ba619761a361536192514251905140515021312075ba63a8b59893b7b37697b5a195819571959685b385216575a471a461942194618498548154a94253425042a6b176a19761a361536192514251312075bab59876a5a19581957195968574658265216575a471a4b19461942194618485649854965491548154))).map Grid.toRows)
private def box30300_5_gram107_run0 : Option (Grid 12) := box30300_5_gram107_run0Rows.map Grid.ofRows
private theorem box30300_5_gram107_run0_eq : (box30300_5_gram106_left.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a7b385a365219497635362973276a193619251321063a893b7b3a73196719572a421945342a6b19761b361a361925142517130312075ba74b963a893b731967096b376a1957195b385b165216561946184a95470636052a942534290425042a6b176a1ba619761a361536192514251905140515021312075ba63a8b59893b7b37697b5a195819571959685b385216575a471a461942194618498548154a94253425042a6b176a19761a361536192514251312075bab59876a5a19581957195968574658265216575a471a4b19461942194618485649854965491548154)) = box30300_5_gram107_run0 := by decide +kernel

private def box30300_5_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram107_run0.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a7b385a365219497635362973276a193619251321063a893b7b3a73196719572a421945342a6b19761b361a361925142517130312075ba74b963a893b731967096b376a1957195b385b165216561946184a95470636052a942534290425042a6b176a1ba619761a361536192514251905140515021312075ba63a8b59893b7b37697b5a195819571959685b385216575a471a461942194618498548154))).map Grid.toRows)
private def box30300_5_gram107_run32 : Option (Grid 12) := box30300_5_gram107_run32Rows.map Grid.ofRows
private theorem box30300_5_gram107_run32_eq : (box30300_5_gram107_run0.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a7b385a365219497635362973276a193619251321063a893b7b3a73196719572a421945342a6b19761b361a361925142517130312075ba74b963a893b731967096b376a1957195b385b165216561946184a95470636052a942534290425042a6b176a1ba619761a361536192514251905140515021312075ba63a8b59893b7b37697b5a195819571959685b385216575a471a461942194618498548154)) = box30300_5_gram107_run32 := by decide +kernel

private def box30300_5_gram107_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram107_run32.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a7b385a365219497635362973276a193619251321063a893b7b3a73196719572a421945342a6b19761b361a361925142517130312075ba74b963a893b731967096b376a1957195b385b165216561946184a95470636052a94253429042))).map Grid.toRows)
private def box30300_5_gram107_run64 : Option (Grid 12) := box30300_5_gram107_run64Rows.map Grid.ofRows
private theorem box30300_5_gram107_run64_eq : (box30300_5_gram107_run32.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a7b385a365219497635362973276a193619251321063a893b7b3a73196719572a421945342a6b19761b361a361925142517130312075ba74b963a893b731967096b376a1957195b385b165216561946184a95470636052a94253429042)) = box30300_5_gram107_run64 := by decide +kernel

private def box30300_5_gram107_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram107_run64.bind (run row30300Orientation.signs 21 0x9321213031203298319893b7b3a7b385a365219497635362973276a193619251321063a893b7b3a73196))).map Grid.toRows)
private def box30300_5_gram107_run96 : Option (Grid 12) := box30300_5_gram107_run96Rows.map Grid.ofRows
private theorem box30300_5_gram107_run96_eq : (box30300_5_gram107_run64.bind (run row30300Orientation.signs 21 0x9321213031203298319893b7b3a7b385a365219497635362973276a193619251321063a893b7b3a73196)) = box30300_5_gram107_run96 := by decide +kernel

private theorem box30300_5_gram107_run : box30300_5_gram106_left.bind (run row30300Orientation.signs 117 0x9321213031203298319893b7b3a7b385a365219497635362973276a193619251321063a893b7b3a73196719572a421945342a6b19761b361a361925142517130312075ba74b963a893b731967096b376a1957195b385b165216561946184a95470636052a942534290425042a6b176a1ba619761a361536192514251905140515021312075ba63a8b59893b7b37697b5a195819571959685b385216575a471a461942194618498548154a94253425042a6b176a19761a361536192514251312075bab59876a5a19581957195968574658265216575a471a4b19461942194618485649854965491548154) = box30300_5_gram107_run96 :=
  run_from_eq row30300Orientation.signs 32 85 0x9321213031203298319893b7b3a7b385a365219497635362973276a193619251321063a893b7b3a73196719572a421945342a6b19761b361a361925142517130312075ba74b963a893b731967096b376a1957195b385b165216561946184a95470636052a942534290425042a6b176a1ba619761a361536192514251905140515021312075ba63a8b59893b7b37697b5a195819571959685b385216575a471a461942194618498548154a94253425042a6b176a19761a361536192514251312075bab59876a5a19581957195968574658265216575a471a4b19461942194618485649854965491548154 box30300_5_gram107_run0_eq (run_from_eq row30300Orientation.signs 32 53 0x9321213031203298319893b7b3a7b385a365219497635362973276a193619251321063a893b7b3a73196719572a421945342a6b19761b361a361925142517130312075ba74b963a893b731967096b376a1957195b385b165216561946184a95470636052a942534290425042a6b176a1ba619761a361536192514251905140515021312075ba63a8b59893b7b37697b5a195819571959685b385216575a471a461942194618498548154 box30300_5_gram107_run32_eq (run_from_eq row30300Orientation.signs 32 21 0x9321213031203298319893b7b3a7b385a365219497635362973276a193619251321063a893b7b3a73196719572a421945342a6b19761b361a361925142517130312075ba74b963a893b731967096b376a1957195b385b165216561946184a95470636052a94253429042 box30300_5_gram107_run64_eq (box30300_5_gram107_run96_eq)))

def box30300_5_gram107 : Tree 12 := .close 117 0x9321213031203298319893b7b3a7b385a365219497635362973276a193619251321063a893b7b3a73196719572a421945342a6b19761b361a361925142517130312075ba74b963a893b731967096b376a1957195b385b165216561946184a95470636052a942534290425042a6b176a1ba619761a361536192514251905140515021312075ba63a8b59893b7b37697b5a195819571959685b385216575a471a461942194618498548154a94253425042a6b176a19761a361536192514251312075bab59876a5a19581957195968574658265216575a471a4b19461942194618485649854965491548154
private theorem box30300_5_gram107_checked : box30300_5_gram107.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram106_left = true :=
  Tree.checkToFrom_close_eq box30300_5_gram107_run (by decide +kernel)

private def box30300_5_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram106_right.bind (run row30300Orientation.signs 32 0x9673976376a1976193613140312071b863a8b19893b78196b376a37697b5a1b587a576a58195ba85a6859685b385b86598658765b1657165216575a4b594b19461946584618485648164965491548154615453424051))).map Grid.toRows)
private def box30300_5_gram108_run0 : Option (Grid 12) := box30300_5_gram108_run0Rows.map Grid.ofRows
private theorem box30300_5_gram108_run0_eq : (box30300_5_gram106_right.bind (run row30300Orientation.signs 32 0x9673976376a1976193613140312071b863a8b19893b78196b376a37697b5a1b587a576a58195ba85a6859685b385b86598658765b1657165216575a4b594b19461946584618485648164965491548154615453424051)) = box30300_5_gram108_run0 := by decide +kernel

private def box30300_5_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram108_run0.bind (run row30300Orientation.signs 11 0x9673976376a1976193613140312071b863a8b19893b7))).map Grid.toRows)
private def box30300_5_gram108_run32 : Option (Grid 12) := box30300_5_gram108_run32Rows.map Grid.ofRows
private theorem box30300_5_gram108_run32_eq : (box30300_5_gram108_run0.bind (run row30300Orientation.signs 11 0x9673976376a1976193613140312071b863a8b19893b7)) = box30300_5_gram108_run32 := by decide +kernel

private theorem box30300_5_gram108_run : box30300_5_gram106_right.bind (run row30300Orientation.signs 43 0x9673976376a1976193613140312071b863a8b19893b78196b376a37697b5a1b587a576a58195ba85a6859685b385b86598658765b1657165216575a4b594b19461946584618485648164965491548154615453424051) = box30300_5_gram108_run32 :=
  run_from_eq row30300Orientation.signs 32 11 0x9673976376a1976193613140312071b863a8b19893b78196b376a37697b5a1b587a576a58195ba85a6859685b385b86598658765b1657165216575a4b594b19461946584618485648164965491548154615453424051 box30300_5_gram108_run0_eq (box30300_5_gram108_run32_eq)

def box30300_5_gram108 : Tree 12 := .close 43 0x9673976376a1976193613140312071b863a8b19893b78196b376a37697b5a1b587a576a58195ba85a6859685b385b86598658765b1657165216575a4b594b19461946584618485648164965491548154615453424051
private theorem box30300_5_gram108_checked : box30300_5_gram108.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram106_right = true :=
  Tree.checkToFrom_close_eq box30300_5_gram108_run (by decide +kernel)

def box30300_5_gram106 : Tree 12 := .split 39 0x75ba539897b5746575a4a942a6b1ba619361314031207465a265216575a46184a6b14051746575a493b8b59842b6819681957465b26575a4b194856496549154b3613120b59854867465b1652165 4 5 (122207307602309) box30300_5_gram107 box30300_5_gram108
private theorem box30300_5_gram106_checked : box30300_5_gram106.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram105_left = true :=
  Tree.checkToFrom_split_eq box30300_5_gram106_run box30300_5_gram106_left_eq box30300_5_gram106_right_eq box30300_5_gram107_checked box30300_5_gram108_checked

private def box30300_5_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram105_right.bind (run row30300Orientation.signs 32 0x619797a671a6719676a57195a6859685a96575a461946584618485649854965491548154a942a6b175ba54b9b59842b6ba86b865b4657465b265a26561949864b5648564a6549654))).map Grid.toRows)
private def box30300_5_gram109_run0 : Option (Grid 12) := box30300_5_gram109_run0Rows.map Grid.ofRows
private theorem box30300_5_gram109_run0_eq : (box30300_5_gram105_right.bind (run row30300Orientation.signs 32 0x619797a671a6719676a57195a6859685a96575a461946584618485649854965491548154a942a6b175ba54b9b59842b6ba86b865b4657465b265a26561949864b5648564a6549654)) = box30300_5_gram109_run0 := by decide +kernel

private def box30300_5_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram109_run0.bind (run row30300Orientation.signs 4 0x619797a671a67196))).map Grid.toRows)
private def box30300_5_gram109_run32 : Option (Grid 12) := box30300_5_gram109_run32Rows.map Grid.ofRows
private theorem box30300_5_gram109_run32_eq : (box30300_5_gram109_run0.bind (run row30300Orientation.signs 4 0x619797a671a67196)) = box30300_5_gram109_run32 := by decide +kernel

private theorem box30300_5_gram109_run : box30300_5_gram105_right.bind (run row30300Orientation.signs 36 0x619797a671a6719676a57195a6859685a96575a461946584618485649854965491548154a942a6b175ba54b9b59842b6ba86b865b4657465b265a26561949864b5648564a6549654) = box30300_5_gram109_run32 :=
  run_from_eq row30300Orientation.signs 32 4 0x619797a671a6719676a57195a6859685a96575a461946584618485649854965491548154a942a6b175ba54b9b59842b6ba86b865b4657465b265a26561949864b5648564a6549654 box30300_5_gram109_run0_eq (box30300_5_gram109_run32_eq)

def box30300_5_gram109 : Tree 12 := .close 36 0x619797a671a6719676a57195a6859685a96575a461946584618485649854965491548154a942a6b175ba54b9b59842b6ba86b865b4657465b265a26561949864b5648564a6549654
private theorem box30300_5_gram109_checked : box30300_5_gram109.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram105_right = true :=
  Tree.checkToFrom_close_eq box30300_5_gram109_run (by decide +kernel)

def box30300_5_gram105 : Tree 12 := .split 10 0x2184b298819681958265b1948564965491545486 5 6 (91245236941926) box30300_5_gram106 box30300_5_gram109
private theorem box30300_5_gram105_checked : box30300_5_gram105.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram104_left = true :=
  Tree.checkToFrom_split_eq box30300_5_gram105_run box30300_5_gram105_left_eq box30300_5_gram105_right_eq box30300_5_gram106_checked box30300_5_gram109_checked

private def box30300_5_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram104_right.bind (run row30300Orientation.signs 1 0x6054))).map Grid.toRows)
private def box30300_5_gram110_run0 : Option (Grid 12) := box30300_5_gram110_run0Rows.map Grid.ofRows
private theorem box30300_5_gram110_run0_eq : (box30300_5_gram104_right.bind (run row30300Orientation.signs 1 0x6054)) = box30300_5_gram110_run0 := by decide +kernel

private theorem box30300_5_gram110_run : box30300_5_gram104_right.bind (run row30300Orientation.signs 1 0x6054) = box30300_5_gram110_run0 :=
  box30300_5_gram110_run0_eq

def box30300_5_gram110 : Tree 12 := .close 1 0x6054
private theorem box30300_5_gram110_checked : box30300_5_gram110.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram104_right = true :=
  Tree.checkToFrom_close_eq box30300_5_gram110_run (by decide +kernel)

def box30300_5_gram104 : Tree 12 := .split 2 0xb465a654 5 6 (104544302561270) box30300_5_gram105 box30300_5_gram110
theorem box30300_5_gram104_checked : box30300_5_gram104.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram78_right = true :=
  Tree.checkToFrom_split_eq box30300_5_gram104_run box30300_5_gram104_left_eq box30300_5_gram104_right_eq box30300_5_gram105_checked box30300_5_gram110_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
