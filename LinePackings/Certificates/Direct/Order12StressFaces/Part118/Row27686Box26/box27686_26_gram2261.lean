module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_26_gram2261_run : box27686_26_gram2260_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2260_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2260_left

private def box27686_26_gram2261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2260_left 0 0 1 7 (-95266550921493) false).map Grid.toRows)
private def box27686_26_gram2261_left : Option (Grid 12) := box27686_26_gram2261_leftRows.map Grid.ofRows
private theorem box27686_26_gram2261_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2260_left 0 0 1 7 (-95266550921493) false = box27686_26_gram2261_left := by decide +kernel

private def box27686_26_gram2261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2260_left 0 0 1 7 (-95266550921493) true).map Grid.toRows)
private def box27686_26_gram2261_right : Option (Grid 12) := box27686_26_gram2261_rightRows.map Grid.ofRows
private theorem box27686_26_gram2261_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2260_left 0 0 1 7 (-95266550921493) true = box27686_26_gram2261_right := by decide +kernel

private def box27686_26_gram2262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2261_left.bind (run row27686Orientation.signs 6 0x753171a575a1753171a57531))).map Grid.toRows)
private def box27686_26_gram2262_run0 : Option (Grid 12) := box27686_26_gram2262_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2262_run0_eq : (box27686_26_gram2261_left.bind (run row27686Orientation.signs 6 0x753171a575a1753171a57531)) = box27686_26_gram2262_run0 := by decide +kernel

private theorem box27686_26_gram2262_run : box27686_26_gram2261_left.bind (run row27686Orientation.signs 6 0x753171a575a1753171a57531) = box27686_26_gram2262_run0 :=
  box27686_26_gram2262_run0_eq

def box27686_26_gram2262 : Tree 12 := .close 6 0x753171a575a1753171a57531
private theorem box27686_26_gram2262_checked : box27686_26_gram2262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2261_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2262_run (by decide +kernel)

private def box27686_26_gram2263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2261_right.bind (run row27686Orientation.signs 3 0x4351547175a1))).map Grid.toRows)
private def box27686_26_gram2263_run0 : Option (Grid 12) := box27686_26_gram2263_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2263_run0_eq : (box27686_26_gram2261_right.bind (run row27686Orientation.signs 3 0x4351547175a1)) = box27686_26_gram2263_run0 := by decide +kernel

private theorem box27686_26_gram2263_run : box27686_26_gram2261_right.bind (run row27686Orientation.signs 3 0x4351547175a1) = box27686_26_gram2263_run0 :=
  box27686_26_gram2263_run0_eq

private def box27686_26_gram2263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2263_run0 0 0 3 7 (79065890324188) false).map Grid.toRows)
private def box27686_26_gram2263_left : Option (Grid 12) := box27686_26_gram2263_leftRows.map Grid.ofRows
private theorem box27686_26_gram2263_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2263_run0 0 0 3 7 (79065890324188) false = box27686_26_gram2263_left := by decide +kernel

private def box27686_26_gram2263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2263_run0 0 0 3 7 (79065890324188) true).map Grid.toRows)
private def box27686_26_gram2263_right : Option (Grid 12) := box27686_26_gram2263_rightRows.map Grid.ofRows
private theorem box27686_26_gram2263_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2263_run0 0 0 3 7 (79065890324188) true = box27686_26_gram2263_right := by decide +kernel

private def box27686_26_gram2264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2263_left.bind (run row27686Orientation.signs 4 0x9741403191734371))).map Grid.toRows)
private def box27686_26_gram2264_run0 : Option (Grid 12) := box27686_26_gram2264_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2264_run0_eq : (box27686_26_gram2263_left.bind (run row27686Orientation.signs 4 0x9741403191734371)) = box27686_26_gram2264_run0 := by decide +kernel

private theorem box27686_26_gram2264_run : box27686_26_gram2263_left.bind (run row27686Orientation.signs 4 0x9741403191734371) = box27686_26_gram2264_run0 :=
  box27686_26_gram2264_run0_eq

private def box27686_26_gram2264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2264_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram2264_left : Option (Grid 12) := box27686_26_gram2264_leftRows.map Grid.ofRows
private theorem box27686_26_gram2264_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2264_run0 0 0 1 10 (129547090978453) false = box27686_26_gram2264_left := by decide +kernel

private def box27686_26_gram2264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2264_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram2264_right : Option (Grid 12) := box27686_26_gram2264_rightRows.map Grid.ofRows
private theorem box27686_26_gram2264_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2264_run0 0 0 1 10 (129547090978453) true = box27686_26_gram2264_right := by decide +kernel

private def box27686_26_gram2265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2264_left.bind (run row27686Orientation.signs 3 0xa05150737051))).map Grid.toRows)
private def box27686_26_gram2265_run0 : Option (Grid 12) := box27686_26_gram2265_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2265_run0_eq : (box27686_26_gram2264_left.bind (run row27686Orientation.signs 3 0xa05150737051)) = box27686_26_gram2265_run0 := by decide +kernel

private theorem box27686_26_gram2265_run : box27686_26_gram2264_left.bind (run row27686Orientation.signs 3 0xa05150737051) = box27686_26_gram2265_run0 :=
  box27686_26_gram2265_run0_eq

private def box27686_26_gram2265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2265_run0 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram2265_left : Option (Grid 12) := box27686_26_gram2265_leftRows.map Grid.ofRows
private theorem box27686_26_gram2265_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2265_run0 0 0 1 7 (-84002507784966) false = box27686_26_gram2265_left := by decide +kernel

private def box27686_26_gram2265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2265_run0 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram2265_right : Option (Grid 12) := box27686_26_gram2265_rightRows.map Grid.ofRows
private theorem box27686_26_gram2265_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2265_run0 0 0 1 7 (-84002507784966) true = box27686_26_gram2265_right := by decide +kernel

private def box27686_26_gram2266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2265_left.bind (run row27686Orientation.signs 32 0xa19491848193917384a0a4908490a980a94090a880a4a0849174849397839873807387a14351a9409740874087a384938193a0735471a051a3415031403198a084a0a940984084a787a380a384939173a073914375a1a471a3715371437175317031))).map Grid.toRows)
private def box27686_26_gram2266_run0 : Option (Grid 12) := box27686_26_gram2266_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2266_run0_eq : (box27686_26_gram2265_left.bind (run row27686Orientation.signs 32 0xa19491848193917384a0a4908490a980a94090a880a4a0849174849397839873807387a14351a9409740874087a384938193a0735471a051a3415031403198a084a0a940984084a787a380a384939173a073914375a1a471a3715371437175317031)) = box27686_26_gram2266_run0 := by decide +kernel

private def box27686_26_gram2266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2266_run0.bind (run row27686Orientation.signs 17 0xa19491848193917384a0a4908490a980a94090a880a4a08491748493978398738073))).map Grid.toRows)
private def box27686_26_gram2266_run32 : Option (Grid 12) := box27686_26_gram2266_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2266_run32_eq : (box27686_26_gram2266_run0.bind (run row27686Orientation.signs 17 0xa19491848193917384a0a4908490a980a94090a880a4a08491748493978398738073)) = box27686_26_gram2266_run32 := by decide +kernel

private theorem box27686_26_gram2266_run : box27686_26_gram2265_left.bind (run row27686Orientation.signs 49 0xa19491848193917384a0a4908490a980a94090a880a4a0849174849397839873807387a14351a9409740874087a384938193a0735471a051a3415031403198a084a0a940984084a787a380a384939173a073914375a1a471a3715371437175317031) = box27686_26_gram2266_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xa19491848193917384a0a4908490a980a94090a880a4a0849174849397839873807387a14351a9409740874087a384938193a0735471a051a3415031403198a084a0a940984084a787a380a384939173a073914375a1a471a3715371437175317031 box27686_26_gram2266_run0_eq (box27686_26_gram2266_run32_eq)

def box27686_26_gram2266 : Tree 12 := .close 49 0xa19491848193917384a0a4908490a980a94090a880a4a0849174849397839873807387a14351a9409740874087a384938193a0735471a051a3415031403198a084a0a940984084a787a380a384939173a073914375a1a471a3715371437175317031
private theorem box27686_26_gram2266_checked : box27686_26_gram2266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2265_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2266_run (by decide +kernel)

private def box27686_26_gram2267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2265_right.bind (run row27686Orientation.signs 32 0x973171949174978387a1874181939173984091749783807387a1819391739174978387a1874184a08493819398a0a940807387a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_26_gram2267_run0 : Option (Grid 12) := box27686_26_gram2267_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2267_run0_eq : (box27686_26_gram2265_right.bind (run row27686Orientation.signs 32 0x973171949174978387a1874181939173984091749783807387a1819391739174978387a1874184a08493819398a0a940807387a3a0739143a471a37143717031)) = box27686_26_gram2267_run0 := by decide +kernel

private theorem box27686_26_gram2267_run : box27686_26_gram2265_right.bind (run row27686Orientation.signs 32 0x973171949174978387a1874181939173984091749783807387a1819391739174978387a1874184a08493819398a0a940807387a3a0739143a471a37143717031) = box27686_26_gram2267_run0 :=
  box27686_26_gram2267_run0_eq

def box27686_26_gram2267 : Tree 12 := .close 32 0x973171949174978387a1874181939173984091749783807387a1819391739174978387a1874184a08493819398a0a940807387a3a0739143a471a37143717031
private theorem box27686_26_gram2267_checked : box27686_26_gram2267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2265_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2267_run (by decide +kernel)

def box27686_26_gram2265 : Tree 12 := .split 3 0xa05150737051 1 7 (-84002507784966) box27686_26_gram2266 box27686_26_gram2267
private theorem box27686_26_gram2265_checked : box27686_26_gram2265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2264_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2265_run box27686_26_gram2265_left_eq box27686_26_gram2265_right_eq box27686_26_gram2266_checked box27686_26_gram2267_checked

private def box27686_26_gram2268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2264_right.bind (run row27686Orientation.signs 4 0x50737051534175a1))).map Grid.toRows)
private def box27686_26_gram2268_run0 : Option (Grid 12) := box27686_26_gram2268_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2268_run0_eq : (box27686_26_gram2264_right.bind (run row27686Orientation.signs 4 0x50737051534175a1)) = box27686_26_gram2268_run0 := by decide +kernel

private theorem box27686_26_gram2268_run : box27686_26_gram2264_right.bind (run row27686Orientation.signs 4 0x50737051534175a1) = box27686_26_gram2268_run0 :=
  box27686_26_gram2268_run0_eq

private def box27686_26_gram2268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2268_run0 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram2268_left : Option (Grid 12) := box27686_26_gram2268_leftRows.map Grid.ofRows
private theorem box27686_26_gram2268_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2268_run0 0 0 1 7 (-84002507784966) false = box27686_26_gram2268_left := by decide +kernel

private def box27686_26_gram2268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2268_run0 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram2268_right : Option (Grid 12) := box27686_26_gram2268_rightRows.map Grid.ofRows
private theorem box27686_26_gram2268_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2268_run0 0 0 1 7 (-84002507784966) true = box27686_26_gram2268_right := by decide +kernel

private def box27686_26_gram2269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2268_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967598438621762184a082a086b996756175967380739843762187a084a0974061a596a38193a983987380736352a3414031a62198a0a9409840213084a787a3a27352738073765395439143635261529571a3514351a0513270974021305273914363725471537143517051503140313270a67587a3917375a1a4715471a3716371537143713271705175317031))).map Grid.toRows)
private def box27686_26_gram2269_run0 : Option (Grid 12) := box27686_26_gram2269_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2269_run0_eq : (box27686_26_gram2268_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967598438621762184a082a086b996756175967380739843762187a084a0974061a596a38193a983987380736352a3414031a62198a0a9409840213084a787a3a27352738073765395439143635261529571a3514351a0513270974021305273914363725471537143517051503140313270a67587a3917375a1a4715471a3716371537143713271705175317031)) = box27686_26_gram2269_run0 := by decide +kernel

private def box27686_26_gram2269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2269_run0.bind (run row27686Orientation.signs 32 0x86b996b898b6967598438621762184a082a086b996756175967380739843762187a084a0974061a596a38193a983987380736352a3414031a62198a0a9409840213084a787a3a273527380737653954391436352))).map Grid.toRows)
private def box27686_26_gram2269_run32 : Option (Grid 12) := box27686_26_gram2269_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2269_run32_eq : (box27686_26_gram2269_run0.bind (run row27686Orientation.signs 32 0x86b996b898b6967598438621762184a082a086b996756175967380739843762187a084a0974061a596a38193a983987380736352a3414031a62198a0a9409840213084a787a3a273527380737653954391436352)) = box27686_26_gram2269_run32 := by decide +kernel

private def box27686_26_gram2269_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2269_run32.bind (run row27686Orientation.signs 10 0x86b996b898b6967598438621762184a082a086b9))).map Grid.toRows)
private def box27686_26_gram2269_run64 : Option (Grid 12) := box27686_26_gram2269_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2269_run64_eq : (box27686_26_gram2269_run32.bind (run row27686Orientation.signs 10 0x86b996b898b6967598438621762184a082a086b9)) = box27686_26_gram2269_run64 := by decide +kernel

private theorem box27686_26_gram2269_run : box27686_26_gram2268_left.bind (run row27686Orientation.signs 74 0x86b996b898b6967598438621762184a082a086b996756175967380739843762187a084a0974061a596a38193a983987380736352a3414031a62198a0a9409840213084a787a3a27352738073765395439143635261529571a3514351a0513270974021305273914363725471537143517051503140313270a67587a3917375a1a4715471a3716371537143713271705175317031) = box27686_26_gram2269_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x86b996b898b6967598438621762184a082a086b996756175967380739843762187a084a0974061a596a38193a983987380736352a3414031a62198a0a9409840213084a787a3a27352738073765395439143635261529571a3514351a0513270974021305273914363725471537143517051503140313270a67587a3917375a1a4715471a3716371537143713271705175317031 box27686_26_gram2269_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x86b996b898b6967598438621762184a082a086b996756175967380739843762187a084a0974061a596a38193a983987380736352a3414031a62198a0a9409840213084a787a3a273527380737653954391436352 box27686_26_gram2269_run32_eq (box27686_26_gram2269_run64_eq))

def box27686_26_gram2269 : Tree 12 := .close 74 0x86b996b898b6967598438621762184a082a086b996756175967380739843762187a084a0974061a596a38193a983987380736352a3414031a62198a0a9409840213084a787a3a27352738073765395439143635261529571a3514351a0513270974021305273914363725471537143517051503140313270a67587a3917375a1a4715471a3716371537143713271705175317031
private theorem box27686_26_gram2269_checked : box27686_26_gram2269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2268_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2269_run (by decide +kernel)

private def box27686_26_gram2270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2268_right.bind (run row27686Orientation.signs 11 0x50314031984084a7807387a175a1a471637143717031))).map Grid.toRows)
private def box27686_26_gram2270_run0 : Option (Grid 12) := box27686_26_gram2270_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2270_run0_eq : (box27686_26_gram2268_right.bind (run row27686Orientation.signs 11 0x50314031984084a7807387a175a1a471637143717031)) = box27686_26_gram2270_run0 := by decide +kernel

private theorem box27686_26_gram2270_run : box27686_26_gram2268_right.bind (run row27686Orientation.signs 11 0x50314031984084a7807387a175a1a471637143717031) = box27686_26_gram2270_run0 :=
  box27686_26_gram2270_run0_eq

private def box27686_26_gram2270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2270_run0 0 0 3 7 (73170009526101) false).map Grid.toRows)
private def box27686_26_gram2270_left : Option (Grid 12) := box27686_26_gram2270_leftRows.map Grid.ofRows
private theorem box27686_26_gram2270_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2270_run0 0 0 3 7 (73170009526101) false = box27686_26_gram2270_left := by decide +kernel

private def box27686_26_gram2270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2270_run0 0 0 3 7 (73170009526101) true).map Grid.toRows)
private def box27686_26_gram2270_right : Option (Grid 12) := box27686_26_gram2270_rightRows.map Grid.ofRows
private theorem box27686_26_gram2270_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2270_run0 0 0 3 7 (73170009526101) true = box27686_26_gram2270_right := by decide +kernel

private def box27686_26_gram2271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2270_left.bind (run row27686Orientation.signs 23 0x635281939873527321736372503132709840974084a787a380a38493a073765391436372a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram2271_run0 : Option (Grid 12) := box27686_26_gram2271_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2271_run0_eq : (box27686_26_gram2270_left.bind (run row27686Orientation.signs 23 0x635281939873527321736372503132709840974084a787a380a38493a073765391436372a3715371437170313270)) = box27686_26_gram2271_run0 := by decide +kernel

private theorem box27686_26_gram2271_run : box27686_26_gram2270_left.bind (run row27686Orientation.signs 23 0x635281939873527321736372503132709840974084a787a380a38493a073765391436372a3715371437170313270) = box27686_26_gram2271_run0 :=
  box27686_26_gram2271_run0_eq

private def box27686_26_gram2271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2271_run0 0 0 1 10 (135206246471571) false).map Grid.toRows)
private def box27686_26_gram2271_left : Option (Grid 12) := box27686_26_gram2271_leftRows.map Grid.ofRows
private theorem box27686_26_gram2271_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2271_run0 0 0 1 10 (135206246471571) false = box27686_26_gram2271_left := by decide +kernel

private def box27686_26_gram2271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2271_run0 0 0 1 10 (135206246471571) true).map Grid.toRows)
private def box27686_26_gram2271_right : Option (Grid 12) := box27686_26_gram2271_rightRows.map Grid.ofRows
private theorem box27686_26_gram2271_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2271_run0 0 0 1 10 (135206246471571) true = box27686_26_gram2271_right := by decide +kernel

private def box27686_26_gram2272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2271_left.bind (run row27686Orientation.signs 32 0x98b696759574978387a195718621762186b996b861a598a396a38193a98391736352a621862121a0a94061a5a675917497839873a27382735273a653765387a175a154a1a471a371a051))).map Grid.toRows)
private def box27686_26_gram2272_run0 : Option (Grid 12) := box27686_26_gram2272_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2272_run0_eq : (box27686_26_gram2271_left.bind (run row27686Orientation.signs 32 0x98b696759574978387a195718621762186b996b861a598a396a38193a98391736352a621862121a0a94061a5a675917497839873a27382735273a653765387a175a154a1a471a371a051)) = box27686_26_gram2272_run0 := by decide +kernel

private def box27686_26_gram2272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2272_run0.bind (run row27686Orientation.signs 5 0x98b696759574978387a1))).map Grid.toRows)
private def box27686_26_gram2272_run32 : Option (Grid 12) := box27686_26_gram2272_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2272_run32_eq : (box27686_26_gram2272_run0.bind (run row27686Orientation.signs 5 0x98b696759574978387a1)) = box27686_26_gram2272_run32 := by decide +kernel

private theorem box27686_26_gram2272_run : box27686_26_gram2271_left.bind (run row27686Orientation.signs 37 0x98b696759574978387a195718621762186b996b861a598a396a38193a98391736352a621862121a0a94061a5a675917497839873a27382735273a653765387a175a154a1a471a371a051) = box27686_26_gram2272_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b696759574978387a195718621762186b996b861a598a396a38193a98391736352a621862121a0a94061a5a675917497839873a27382735273a653765387a175a154a1a471a371a051 box27686_26_gram2272_run0_eq (box27686_26_gram2272_run32_eq)

def box27686_26_gram2272 : Tree 12 := .close 37 0x98b696759574978387a195718621762186b996b861a598a396a38193a98391736352a621862121a0a94061a5a675917497839873a27382735273a653765387a175a154a1a471a371a051
private theorem box27686_26_gram2272_checked : box27686_26_gram2272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2271_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2272_run (by decide +kernel)

private def box27686_26_gram2273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2271_right.bind (run row27686Orientation.signs 32 0x826121a086b996b89675617598a38193a98397839873a27382739543914387a19571a051a341503186217621a940974086b943a761a596a38193a653765398439143904363525371a341403184a0a94043a7a67582735273807387a175a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_26_gram2273_run0 : Option (Grid 12) := box27686_26_gram2273_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2273_run0_eq : (box27686_26_gram2271_right.bind (run row27686Orientation.signs 32 0x826121a086b996b89675617598a38193a98397839873a27382739543914387a19571a051a341503186217621a940974086b943a761a596a38193a653765398439143904363525371a341403184a0a94043a7a67582735273807387a175a154a182a1a471a371a051)) = box27686_26_gram2273_run0 := by decide +kernel

private def box27686_26_gram2273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2273_run0.bind (run row27686Orientation.signs 20 0x826121a086b996b89675617598a38193a98397839873a27382739543914387a19571a051a3415031))).map Grid.toRows)
private def box27686_26_gram2273_run32 : Option (Grid 12) := box27686_26_gram2273_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2273_run32_eq : (box27686_26_gram2273_run0.bind (run row27686Orientation.signs 20 0x826121a086b996b89675617598a38193a98397839873a27382739543914387a19571a051a3415031)) = box27686_26_gram2273_run32 := by decide +kernel

private theorem box27686_26_gram2273_run : box27686_26_gram2271_right.bind (run row27686Orientation.signs 52 0x826121a086b996b89675617598a38193a98397839873a27382739543914387a19571a051a341503186217621a940974086b943a761a596a38193a653765398439143904363525371a341403184a0a94043a7a67582735273807387a175a154a182a1a471a371a051) = box27686_26_gram2273_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x826121a086b996b89675617598a38193a98397839873a27382739543914387a19571a051a341503186217621a940974086b943a761a596a38193a653765398439143904363525371a341403184a0a94043a7a67582735273807387a175a154a182a1a471a371a051 box27686_26_gram2273_run0_eq (box27686_26_gram2273_run32_eq)

def box27686_26_gram2273 : Tree 12 := .close 52 0x826121a086b996b89675617598a38193a98397839873a27382739543914387a19571a051a341503186217621a940974086b943a761a596a38193a653765398439143904363525371a341403184a0a94043a7a67582735273807387a175a154a182a1a471a371a051
private theorem box27686_26_gram2273_checked : box27686_26_gram2273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2271_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2273_run (by decide +kernel)

def box27686_26_gram2271 : Tree 12 := .split 23 0x635281939873527321736372503132709840974084a787a380a38493a073765391436372a3715371437170313270 1 10 (135206246471571) box27686_26_gram2272 box27686_26_gram2273
private theorem box27686_26_gram2271_checked : box27686_26_gram2271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2270_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2271_run box27686_26_gram2271_left_eq box27686_26_gram2271_right_eq box27686_26_gram2272_checked box27686_26_gram2273_checked

private def box27686_26_gram2274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2270_right.bind (run row27686Orientation.signs 29 0x61a5a653635281939873a2735273217380739143637232709840974084a787a380a38493a07376536372a3715371437132717051753170313270))).map Grid.toRows)
private def box27686_26_gram2274_run0 : Option (Grid 12) := box27686_26_gram2274_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2274_run0_eq : (box27686_26_gram2270_right.bind (run row27686Orientation.signs 29 0x61a5a653635281939873a2735273217380739143637232709840974084a787a380a38493a07376536372a3715371437132717051753170313270)) = box27686_26_gram2274_run0 := by decide +kernel

private theorem box27686_26_gram2274_run : box27686_26_gram2270_right.bind (run row27686Orientation.signs 29 0x61a5a653635281939873a2735273217380739143637232709840974084a787a380a38493a07376536372a3715371437132717051753170313270) = box27686_26_gram2274_run0 :=
  box27686_26_gram2274_run0_eq

private def box27686_26_gram2274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2274_run0 0 0 1 10 (135206246471571) false).map Grid.toRows)
private def box27686_26_gram2274_left : Option (Grid 12) := box27686_26_gram2274_leftRows.map Grid.ofRows
private theorem box27686_26_gram2274_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2274_run0 0 0 1 10 (135206246471571) false = box27686_26_gram2274_left := by decide +kernel

private def box27686_26_gram2274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2274_run0 0 0 1 10 (135206246471571) true).map Grid.toRows)
private def box27686_26_gram2274_right : Option (Grid 12) := box27686_26_gram2274_rightRows.map Grid.ofRows
private theorem box27686_26_gram2274_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2274_run0 0 0 1 10 (135206246471571) true = box27686_26_gram2274_right := by decide +kernel

private def box27686_26_gram2275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2274_left.bind (run row27686Orientation.signs 32 0x98b696759574978387a1957186217621984086b996b861a596a390a384938193917376539843a621862184a082a021a0a980a94043a761a5a6759783a273807387a175a154a182a1a471a371a051a621))).map Grid.toRows)
private def box27686_26_gram2275_run0 : Option (Grid 12) := box27686_26_gram2275_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2275_run0_eq : (box27686_26_gram2274_left.bind (run row27686Orientation.signs 32 0x98b696759574978387a1957186217621984086b996b861a596a390a384938193917376539843a621862184a082a021a0a980a94043a761a5a6759783a273807387a175a154a182a1a471a371a051a621)) = box27686_26_gram2275_run0 := by decide +kernel

private def box27686_26_gram2275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2275_run0.bind (run row27686Orientation.signs 8 0x98b696759574978387a1957186217621))).map Grid.toRows)
private def box27686_26_gram2275_run32 : Option (Grid 12) := box27686_26_gram2275_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2275_run32_eq : (box27686_26_gram2275_run0.bind (run row27686Orientation.signs 8 0x98b696759574978387a1957186217621)) = box27686_26_gram2275_run32 := by decide +kernel

private theorem box27686_26_gram2275_run : box27686_26_gram2274_left.bind (run row27686Orientation.signs 40 0x98b696759574978387a1957186217621984086b996b861a596a390a384938193917376539843a621862184a082a021a0a980a94043a761a5a6759783a273807387a175a154a182a1a471a371a051a621) = box27686_26_gram2275_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b696759574978387a1957186217621984086b996b861a596a390a384938193917376539843a621862184a082a021a0a980a94043a761a5a6759783a273807387a175a154a182a1a471a371a051a621 box27686_26_gram2275_run0_eq (box27686_26_gram2275_run32_eq)

def box27686_26_gram2275 : Tree 12 := .close 40 0x98b696759574978387a1957186217621984086b996b861a596a390a384938193917376539843a621862184a082a021a0a980a94043a761a5a6759783a273807387a175a154a182a1a471a371a051a621
private theorem box27686_26_gram2275_checked : box27686_26_gram2275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2274_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2275_run (by decide +kernel)

private def box27686_26_gram2276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2274_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759783984387a195718621762184a082a0974086b961a596a38193807376539843954391436352957153714031a62184a021a0a94043a761a5a67587a3a2735273a073a65375a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_26_gram2276_run0 : Option (Grid 12) := box27686_26_gram2276_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2276_run0_eq : (box27686_26_gram2274_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759783984387a195718621762184a082a0974086b961a596a38193807376539843954391436352957153714031a62184a021a0a94043a761a5a67587a3a2735273a073a65375a154a182a1a471a371a051)) = box27686_26_gram2276_run0 := by decide +kernel

private def box27686_26_gram2276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2276_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696759783984387a195718621762184a082a0))).map Grid.toRows)
private def box27686_26_gram2276_run32 : Option (Grid 12) := box27686_26_gram2276_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2276_run32_eq : (box27686_26_gram2276_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696759783984387a195718621762184a082a0)) = box27686_26_gram2276_run32 := by decide +kernel

private theorem box27686_26_gram2276_run : box27686_26_gram2274_right.bind (run row27686Orientation.signs 44 0x86b996b898b696759783984387a195718621762184a082a0974086b961a596a38193807376539843954391436352957153714031a62184a021a0a94043a761a5a67587a3a2735273a073a65375a154a182a1a471a371a051) = box27686_26_gram2276_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86b996b898b696759783984387a195718621762184a082a0974086b961a596a38193807376539843954391436352957153714031a62184a021a0a94043a761a5a67587a3a2735273a073a65375a154a182a1a471a371a051 box27686_26_gram2276_run0_eq (box27686_26_gram2276_run32_eq)

def box27686_26_gram2276 : Tree 12 := .close 44 0x86b996b898b696759783984387a195718621762184a082a0974086b961a596a38193807376539843954391436352957153714031a62184a021a0a94043a761a5a67587a3a2735273a073a65375a154a182a1a471a371a051
private theorem box27686_26_gram2276_checked : box27686_26_gram2276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2274_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2276_run (by decide +kernel)

def box27686_26_gram2274 : Tree 12 := .split 29 0x61a5a653635281939873a2735273217380739143637232709840974084a787a380a38493a07376536372a3715371437132717051753170313270 1 10 (135206246471571) box27686_26_gram2275 box27686_26_gram2276
private theorem box27686_26_gram2274_checked : box27686_26_gram2274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2270_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2274_run box27686_26_gram2274_left_eq box27686_26_gram2274_right_eq box27686_26_gram2275_checked box27686_26_gram2276_checked

def box27686_26_gram2270 : Tree 12 := .split 11 0x50314031984084a7807387a175a1a471637143717031 3 7 (73170009526101) box27686_26_gram2271 box27686_26_gram2274
private theorem box27686_26_gram2270_checked : box27686_26_gram2270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2268_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2270_run box27686_26_gram2270_left_eq box27686_26_gram2270_right_eq box27686_26_gram2271_checked box27686_26_gram2274_checked

def box27686_26_gram2268 : Tree 12 := .split 4 0x50737051534175a1 1 7 (-84002507784966) box27686_26_gram2269 box27686_26_gram2270
private theorem box27686_26_gram2268_checked : box27686_26_gram2268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2264_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2268_run box27686_26_gram2268_left_eq box27686_26_gram2268_right_eq box27686_26_gram2269_checked box27686_26_gram2270_checked

def box27686_26_gram2264 : Tree 12 := .split 4 0x9741403191734371 1 10 (129547090978453) box27686_26_gram2265 box27686_26_gram2268
private theorem box27686_26_gram2264_checked : box27686_26_gram2264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2263_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2264_run box27686_26_gram2264_left_eq box27686_26_gram2264_right_eq box27686_26_gram2265_checked box27686_26_gram2268_checked

private def box27686_26_gram2277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2263_right.bind (run row27686Orientation.signs 7 0x3210213043713271973187317531))).map Grid.toRows)
private def box27686_26_gram2277_run0 : Option (Grid 12) := box27686_26_gram2277_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2277_run0_eq : (box27686_26_gram2263_right.bind (run row27686Orientation.signs 7 0x3210213043713271973187317531)) = box27686_26_gram2277_run0 := by decide +kernel

private theorem box27686_26_gram2277_run : box27686_26_gram2263_right.bind (run row27686Orientation.signs 7 0x3210213043713271973187317531) = box27686_26_gram2277_run0 :=
  box27686_26_gram2277_run0_eq

private def box27686_26_gram2277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2277_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram2277_left : Option (Grid 12) := box27686_26_gram2277_leftRows.map Grid.ofRows
private theorem box27686_26_gram2277_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2277_run0 0 0 1 10 (129547090978453) false = box27686_26_gram2277_left := by decide +kernel

private def box27686_26_gram2277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2277_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram2277_right : Option (Grid 12) := box27686_26_gram2277_rightRows.map Grid.ofRows
private theorem box27686_26_gram2277_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2277_run0 0 0 1 10 (129547090978453) true = box27686_26_gram2277_right := by decide +kernel

private def box27686_26_gram2278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2277_left.bind (run row27686Orientation.signs 7 0xa05140315073705184a775a1a471))).map Grid.toRows)
private def box27686_26_gram2278_run0 : Option (Grid 12) := box27686_26_gram2278_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2278_run0_eq : (box27686_26_gram2277_left.bind (run row27686Orientation.signs 7 0xa05140315073705184a775a1a471)) = box27686_26_gram2278_run0 := by decide +kernel

private theorem box27686_26_gram2278_run : box27686_26_gram2277_left.bind (run row27686Orientation.signs 7 0xa05140315073705184a775a1a471) = box27686_26_gram2278_run0 :=
  box27686_26_gram2278_run0_eq

private def box27686_26_gram2278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2278_run0 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram2278_left : Option (Grid 12) := box27686_26_gram2278_leftRows.map Grid.ofRows
private theorem box27686_26_gram2278_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2278_run0 0 0 1 7 (-84002507784966) false = box27686_26_gram2278_left := by decide +kernel

private def box27686_26_gram2278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2278_run0 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram2278_right : Option (Grid 12) := box27686_26_gram2278_rightRows.map Grid.ofRows
private theorem box27686_26_gram2278_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2278_run0 0 0 1 7 (-84002507784966) true = box27686_26_gram2278_right := by decide +kernel

private def box27686_26_gram2279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2278_left.bind (run row27686Orientation.signs 24 0x817487a38493a37143717351435198a084a0a940984071a5a3758493a073807375a1a4715471a3715371437175317031))).map Grid.toRows)
private def box27686_26_gram2279_run0 : Option (Grid 12) := box27686_26_gram2279_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2279_run0_eq : (box27686_26_gram2278_left.bind (run row27686Orientation.signs 24 0x817487a38493a37143717351435198a084a0a940984071a5a3758493a073807375a1a4715471a3715371437175317031)) = box27686_26_gram2279_run0 := by decide +kernel

private theorem box27686_26_gram2279_run : box27686_26_gram2278_left.bind (run row27686Orientation.signs 24 0x817487a38493a37143717351435198a084a0a940984071a5a3758493a073807375a1a4715471a3715371437175317031) = box27686_26_gram2279_run0 :=
  box27686_26_gram2279_run0_eq

def box27686_26_gram2279 : Tree 12 := .close 24 0x817487a38493a37143717351435198a084a0a940984071a5a3758493a073807375a1a4715471a3715371437175317031
private theorem box27686_26_gram2279_checked : box27686_26_gram2279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2278_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2279_run (by decide +kernel)

private def box27686_26_gram2280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2278_right.bind (run row27686Orientation.signs 28 0x87a187a0807387a0807387a0807387a0807387a0819380739143435198a087a03270a94080735471705187a3a07375a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram2280_run0 : Option (Grid 12) := box27686_26_gram2280_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2280_run0_eq : (box27686_26_gram2278_right.bind (run row27686Orientation.signs 28 0x87a187a0807387a0807387a0807387a0807387a0819380739143435198a087a03270a94080735471705187a3a07375a1a471a37143717031)) = box27686_26_gram2280_run0 := by decide +kernel

private theorem box27686_26_gram2280_run : box27686_26_gram2278_right.bind (run row27686Orientation.signs 28 0x87a187a0807387a0807387a0807387a0807387a0819380739143435198a087a03270a94080735471705187a3a07375a1a471a37143717031) = box27686_26_gram2280_run0 :=
  box27686_26_gram2280_run0_eq

private def box27686_26_gram2280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2280_run0 0 0 3 7 (84961771122275) false).map Grid.toRows)
private def box27686_26_gram2280_left : Option (Grid 12) := box27686_26_gram2280_leftRows.map Grid.ofRows
private theorem box27686_26_gram2280_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2280_run0 0 0 3 7 (84961771122275) false = box27686_26_gram2280_left := by decide +kernel

private def box27686_26_gram2280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2280_run0 0 0 3 7 (84961771122275) true).map Grid.toRows)
private def box27686_26_gram2280_right : Option (Grid 12) := box27686_26_gram2280_rightRows.map Grid.ofRows
private theorem box27686_26_gram2280_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2280_run0 0 0 3 7 (84961771122275) true = box27686_26_gram2280_right := by decide +kernel

private def box27686_26_gram2281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2280_left.bind (run row27686Orientation.signs 12 0x9174978387a18731819391739174978387a1819391434371))).map Grid.toRows)
private def box27686_26_gram2281_run0 : Option (Grid 12) := box27686_26_gram2281_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2281_run0_eq : (box27686_26_gram2280_left.bind (run row27686Orientation.signs 12 0x9174978387a18731819391739174978387a1819391434371)) = box27686_26_gram2281_run0 := by decide +kernel

private theorem box27686_26_gram2281_run : box27686_26_gram2280_left.bind (run row27686Orientation.signs 12 0x9174978387a18731819391739174978387a1819391434371) = box27686_26_gram2281_run0 :=
  box27686_26_gram2281_run0_eq

def box27686_26_gram2281 : Tree 12 := .close 12 0x9174978387a18731819391739174978387a1819391434371
private theorem box27686_26_gram2281_checked : box27686_26_gram2281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2280_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2281_run (by decide +kernel)

private def box27686_26_gram2282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2280_right.bind (run row27686Orientation.signs 32 0x98b6967597838621762187a082a098409740213096b86175849381938673827380739843954363526152763295719531403187a084a0327063205273a07380736073765391436372a3716371537143713271705175317031))).map Grid.toRows)
private def box27686_26_gram2282_run0 : Option (Grid 12) := box27686_26_gram2282_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2282_run0_eq : (box27686_26_gram2280_right.bind (run row27686Orientation.signs 32 0x98b6967597838621762187a082a098409740213096b86175849381938673827380739843954363526152763295719531403187a084a0327063205273a07380736073765391436372a3716371537143713271705175317031)) = box27686_26_gram2282_run0 := by decide +kernel

private def box27686_26_gram2282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2282_run0.bind (run row27686Orientation.signs 12 0x98b6967597838621762187a082a098409740213096b86175))).map Grid.toRows)
private def box27686_26_gram2282_run32 : Option (Grid 12) := box27686_26_gram2282_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2282_run32_eq : (box27686_26_gram2282_run0.bind (run row27686Orientation.signs 12 0x98b6967597838621762187a082a098409740213096b86175)) = box27686_26_gram2282_run32 := by decide +kernel

private theorem box27686_26_gram2282_run : box27686_26_gram2280_right.bind (run row27686Orientation.signs 44 0x98b6967597838621762187a082a098409740213096b86175849381938673827380739843954363526152763295719531403187a084a0327063205273a07380736073765391436372a3716371537143713271705175317031) = box27686_26_gram2282_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b6967597838621762187a082a098409740213096b86175849381938673827380739843954363526152763295719531403187a084a0327063205273a07380736073765391436372a3716371537143713271705175317031 box27686_26_gram2282_run0_eq (box27686_26_gram2282_run32_eq)

def box27686_26_gram2282 : Tree 12 := .close 44 0x98b6967597838621762187a082a098409740213096b86175849381938673827380739843954363526152763295719531403187a084a0327063205273a07380736073765391436372a3716371537143713271705175317031
private theorem box27686_26_gram2282_checked : box27686_26_gram2282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2280_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2282_run (by decide +kernel)

def box27686_26_gram2280 : Tree 12 := .split 28 0x87a187a0807387a0807387a0807387a0807387a0819380739143435198a087a03270a94080735471705187a3a07375a1a471a37143717031 3 7 (84961771122275) box27686_26_gram2281 box27686_26_gram2282
private theorem box27686_26_gram2280_checked : box27686_26_gram2280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2278_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2280_run box27686_26_gram2280_left_eq box27686_26_gram2280_right_eq box27686_26_gram2281_checked box27686_26_gram2282_checked

def box27686_26_gram2278 : Tree 12 := .split 7 0xa05140315073705184a775a1a471 1 7 (-84002507784966) box27686_26_gram2279 box27686_26_gram2280
private theorem box27686_26_gram2278_checked : box27686_26_gram2278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2277_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2278_run box27686_26_gram2278_left_eq box27686_26_gram2278_right_eq box27686_26_gram2279_checked box27686_26_gram2280_checked

private def box27686_26_gram2283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2277_right.bind (run row27686Orientation.signs 5 0x637250315073537175a1))).map Grid.toRows)
private def box27686_26_gram2283_run0 : Option (Grid 12) := box27686_26_gram2283_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2283_run0_eq : (box27686_26_gram2277_right.bind (run row27686Orientation.signs 5 0x637250315073537175a1)) = box27686_26_gram2283_run0 := by decide +kernel

private theorem box27686_26_gram2283_run : box27686_26_gram2277_right.bind (run row27686Orientation.signs 5 0x637250315073537175a1) = box27686_26_gram2283_run0 :=
  box27686_26_gram2283_run0_eq

private def box27686_26_gram2283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2283_run0 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram2283_left : Option (Grid 12) := box27686_26_gram2283_leftRows.map Grid.ofRows
private theorem box27686_26_gram2283_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2283_run0 0 0 1 7 (-84002507784966) false = box27686_26_gram2283_left := by decide +kernel

private def box27686_26_gram2283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2283_run0 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram2283_right : Option (Grid 12) := box27686_26_gram2283_rightRows.map Grid.ofRows
private theorem box27686_26_gram2283_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2283_run0 0 0 1 7 (-84002507784966) true = box27686_26_gram2283_right := by decide +kernel

private def box27686_26_gram2284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2283_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_26_gram2284_run0 : Option (Grid 12) := box27686_26_gram2284_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2284_run0_eq : (box27686_26_gram2283_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_26_gram2284_run0 := by decide +kernel

private theorem box27686_26_gram2284_run : box27686_26_gram2283_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_26_gram2284_run0 :=
  box27686_26_gram2284_run0_eq

def box27686_26_gram2284 : Tree 12 := .close 2 0xa1757531
private theorem box27686_26_gram2284_checked : box27686_26_gram2284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2283_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2284_run (by decide +kernel)

private def box27686_26_gram2285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2283_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762182a086b996b896756175807398438621762187a084a082a061758073762187a061a584938193807376539543914363529571a62198a0a9409740213043a787a380a3a273527391436152a3514351a0515031403132702130527363725471537170513270765375a1a471437170517031))).map Grid.toRows)
private def box27686_26_gram2285_run0 : Option (Grid 12) := box27686_26_gram2285_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2285_run0_eq : (box27686_26_gram2283_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762182a086b996b896756175807398438621762187a084a082a061758073762187a061a584938193807376539543914363529571a62198a0a9409740213043a787a380a3a273527391436152a3514351a0515031403132702130527363725471537170513270765375a1a471437170517031)) = box27686_26_gram2285_run0 := by decide +kernel

private def box27686_26_gram2285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2285_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762182a086b996b896756175807398438621762187a084a082a061758073762187a061a58493819380737653954391436352))).map Grid.toRows)
private def box27686_26_gram2285_run32 : Option (Grid 12) := box27686_26_gram2285_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2285_run32_eq : (box27686_26_gram2285_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762182a086b996b896756175807398438621762187a084a082a061758073762187a061a58493819380737653954391436352)) = box27686_26_gram2285_run32 := by decide +kernel

private theorem box27686_26_gram2285_run : box27686_26_gram2283_right.bind (run row27686Orientation.signs 64 0x63b996b8b39898b6637596718621762182a086b996b896756175807398438621762187a084a082a061758073762187a061a584938193807376539543914363529571a62198a0a9409740213043a787a380a3a273527391436152a3514351a0515031403132702130527363725471537170513270765375a1a471437170517031) = box27686_26_gram2285_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x63b996b8b39898b6637596718621762182a086b996b896756175807398438621762187a084a082a061758073762187a061a584938193807376539543914363529571a62198a0a9409740213043a787a380a3a273527391436152a3514351a0515031403132702130527363725471537170513270765375a1a471437170517031 box27686_26_gram2285_run0_eq (box27686_26_gram2285_run32_eq)

def box27686_26_gram2285 : Tree 12 := .close 64 0x63b996b8b39898b6637596718621762182a086b996b896756175807398438621762187a084a082a061758073762187a061a584938193807376539543914363529571a62198a0a9409740213043a787a380a3a273527391436152a3514351a0515031403132702130527363725471537170513270765375a1a471437170517031
private theorem box27686_26_gram2285_checked : box27686_26_gram2285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2283_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2285_run (by decide +kernel)

def box27686_26_gram2283 : Tree 12 := .split 5 0x637250315073537175a1 1 7 (-84002507784966) box27686_26_gram2284 box27686_26_gram2285
private theorem box27686_26_gram2283_checked : box27686_26_gram2283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2277_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2283_run box27686_26_gram2283_left_eq box27686_26_gram2283_right_eq box27686_26_gram2284_checked box27686_26_gram2285_checked

def box27686_26_gram2277 : Tree 12 := .split 7 0x3210213043713271973187317531 1 10 (129547090978453) box27686_26_gram2278 box27686_26_gram2283
private theorem box27686_26_gram2277_checked : box27686_26_gram2277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2263_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2277_run box27686_26_gram2277_left_eq box27686_26_gram2277_right_eq box27686_26_gram2278_checked box27686_26_gram2283_checked

def box27686_26_gram2263 : Tree 12 := .split 3 0x4351547175a1 3 7 (79065890324188) box27686_26_gram2264 box27686_26_gram2277
private theorem box27686_26_gram2263_checked : box27686_26_gram2263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2261_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2263_run box27686_26_gram2263_left_eq box27686_26_gram2263_right_eq box27686_26_gram2264_checked box27686_26_gram2277_checked

def box27686_26_gram2261 : Tree 12 := .split 0 0x0 1 7 (-95266550921493) box27686_26_gram2262 box27686_26_gram2263
theorem box27686_26_gram2261_checked : box27686_26_gram2261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2260_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2261_run box27686_26_gram2261_left_eq box27686_26_gram2261_right_eq box27686_26_gram2262_checked box27686_26_gram2263_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
