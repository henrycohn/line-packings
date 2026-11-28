module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box08.Bounds

/-! # Gram checks for row 12077 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12077_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram19_left.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_8_gram20_run0 : Option (Grid 12) := box12077_8_gram20_run0Rows.map Grid.ofRows
private theorem box12077_8_gram20_run0_eq : (box12077_8_gram19_left.bind (run row12077Orientation.signs 1 0xa285)) = box12077_8_gram20_run0 := by decide +kernel

private theorem box12077_8_gram20_run : box12077_8_gram19_left.bind (run row12077Orientation.signs 1 0xa285) = box12077_8_gram20_run0 :=
  box12077_8_gram20_run0_eq

private def box12077_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram20_run0 0 0 10 11 (-160892363325204) false).map Grid.toRows)
private def box12077_8_gram20_left : Option (Grid 12) := box12077_8_gram20_leftRows.map Grid.ofRows
private theorem box12077_8_gram20_left_eq : splitChild? row12077Orientation.signs box12077_8_gram20_run0 0 0 10 11 (-160892363325204) false = box12077_8_gram20_left := by decide +kernel

private def box12077_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram20_run0 0 0 10 11 (-160892363325204) true).map Grid.toRows)
private def box12077_8_gram20_right : Option (Grid 12) := box12077_8_gram20_rightRows.map Grid.ofRows
private theorem box12077_8_gram20_right_eq : splitChild? row12077Orientation.signs box12077_8_gram20_run0 0 0 10 11 (-160892363325204) true = box12077_8_gram20_right := by decide +kernel

private theorem box12077_8_gram21_run : box12077_8_gram20_left.bind (run row12077Orientation.signs 0 0x0) = box12077_8_gram20_left :=
  run_from_zero row12077Orientation.signs 0 box12077_8_gram20_left

private def box12077_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram20_left 0 0 8 10 (-91561698861648) false).map Grid.toRows)
private def box12077_8_gram21_left : Option (Grid 12) := box12077_8_gram21_leftRows.map Grid.ofRows
private theorem box12077_8_gram21_left_eq : splitChild? row12077Orientation.signs box12077_8_gram20_left 0 0 8 10 (-91561698861648) false = box12077_8_gram21_left := by decide +kernel

private def box12077_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram20_left 0 0 8 10 (-91561698861648) true).map Grid.toRows)
private def box12077_8_gram21_right : Option (Grid 12) := box12077_8_gram21_rightRows.map Grid.ofRows
private theorem box12077_8_gram21_right_eq : splitChild? row12077Orientation.signs box12077_8_gram20_left 0 0 8 10 (-91561698861648) true = box12077_8_gram21_right := by decide +kernel

private def box12077_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram21_left.bind (run row12077Orientation.signs 1 0x84a5))).map Grid.toRows)
private def box12077_8_gram22_run0 : Option (Grid 12) := box12077_8_gram22_run0Rows.map Grid.ofRows
private theorem box12077_8_gram22_run0_eq : (box12077_8_gram21_left.bind (run row12077Orientation.signs 1 0x84a5)) = box12077_8_gram22_run0 := by decide +kernel

private theorem box12077_8_gram22_run : box12077_8_gram21_left.bind (run row12077Orientation.signs 1 0x84a5) = box12077_8_gram22_run0 :=
  box12077_8_gram22_run0_eq

private def box12077_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram22_run0 0 0 10 11 (-184002584813056) false).map Grid.toRows)
private def box12077_8_gram22_left : Option (Grid 12) := box12077_8_gram22_leftRows.map Grid.ofRows
private theorem box12077_8_gram22_left_eq : splitChild? row12077Orientation.signs box12077_8_gram22_run0 0 0 10 11 (-184002584813056) false = box12077_8_gram22_left := by decide +kernel

private def box12077_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram22_run0 0 0 10 11 (-184002584813056) true).map Grid.toRows)
private def box12077_8_gram22_right : Option (Grid 12) := box12077_8_gram22_rightRows.map Grid.ofRows
private theorem box12077_8_gram22_right_eq : splitChild? row12077Orientation.signs box12077_8_gram22_run0 0 0 10 11 (-184002584813056) true = box12077_8_gram22_right := by decide +kernel

private def box12077_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram22_left.bind (run row12077Orientation.signs 9 0x97baa3b7b3a7a9b7a3b774baa9b8a3b8b4a8))).map Grid.toRows)
private def box12077_8_gram23_run0 : Option (Grid 12) := box12077_8_gram23_run0Rows.map Grid.ofRows
private theorem box12077_8_gram23_run0_eq : (box12077_8_gram22_left.bind (run row12077Orientation.signs 9 0x97baa3b7b3a7a9b7a3b774baa9b8a3b8b4a8)) = box12077_8_gram23_run0 := by decide +kernel

private theorem box12077_8_gram23_run : box12077_8_gram22_left.bind (run row12077Orientation.signs 9 0x97baa3b7b3a7a9b7a3b774baa9b8a3b8b4a8) = box12077_8_gram23_run0 :=
  box12077_8_gram23_run0_eq

private def box12077_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram23_run0 0 0 8 10 (-103116809605574) false).map Grid.toRows)
private def box12077_8_gram23_left : Option (Grid 12) := box12077_8_gram23_leftRows.map Grid.ofRows
private theorem box12077_8_gram23_left_eq : splitChild? row12077Orientation.signs box12077_8_gram23_run0 0 0 8 10 (-103116809605574) false = box12077_8_gram23_left := by decide +kernel

private def box12077_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram23_run0 0 0 8 10 (-103116809605574) true).map Grid.toRows)
private def box12077_8_gram23_right : Option (Grid 12) := box12077_8_gram23_rightRows.map Grid.ofRows
private theorem box12077_8_gram23_right_eq : splitChild? row12077Orientation.signs box12077_8_gram23_run0 0 0 8 10 (-103116809605574) true = box12077_8_gram23_right := by decide +kernel

private def box12077_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram23_left.bind (run row12077Orientation.signs 32 0xa64343616150a6306130513060b853a86398a3b7b3a7b0a7a085a364a073b063b0535062603251a03260432093b863b870a8b3a793b6a0856084a364a07350624031432042868295608470644031432095b865b8a0b8b5a843a6b5864286b084403163b865a8a3b7b3a743a682a665a3a6b876b863b853a8a3b7b3a787baa6b984b9a9b8a3b8b4a8a9b7a285))).map Grid.toRows)
private def box12077_8_gram24_run0 : Option (Grid 12) := box12077_8_gram24_run0Rows.map Grid.ofRows
private theorem box12077_8_gram24_run0_eq : (box12077_8_gram23_left.bind (run row12077Orientation.signs 32 0xa64343616150a6306130513060b853a86398a3b7b3a7b0a7a085a364a073b063b0535062603251a03260432093b863b870a8b3a793b6a0856084a364a07350624031432042868295608470644031432095b865b8a0b8b5a843a6b5864286b084403163b865a8a3b7b3a743a682a665a3a6b876b863b853a8a3b7b3a787baa6b984b9a9b8a3b8b4a8a9b7a285)) = box12077_8_gram24_run0 := by decide +kernel

private def box12077_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram24_run0.bind (run row12077Orientation.signs 32 0xa64343616150a6306130513060b853a86398a3b7b3a7b0a7a085a364a073b063b0535062603251a03260432093b863b870a8b3a793b6a0856084a364a0735062403143204286829560847064))).map Grid.toRows)
private def box12077_8_gram24_run32 : Option (Grid 12) := box12077_8_gram24_run32Rows.map Grid.ofRows
private theorem box12077_8_gram24_run32_eq : (box12077_8_gram24_run0.bind (run row12077Orientation.signs 32 0xa64343616150a6306130513060b853a86398a3b7b3a7b0a7a085a364a073b063b0535062603251a03260432093b863b870a8b3a793b6a0856084a364a0735062403143204286829560847064)) = box12077_8_gram24_run32 := by decide +kernel

private def box12077_8_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram24_run32.bind (run row12077Orientation.signs 6 0xa64343616150a63061305130))).map Grid.toRows)
private def box12077_8_gram24_run64 : Option (Grid 12) := box12077_8_gram24_run64Rows.map Grid.ofRows
private theorem box12077_8_gram24_run64_eq : (box12077_8_gram24_run32.bind (run row12077Orientation.signs 6 0xa64343616150a63061305130)) = box12077_8_gram24_run64 := by decide +kernel

private theorem box12077_8_gram24_run : box12077_8_gram23_left.bind (run row12077Orientation.signs 70 0xa64343616150a6306130513060b853a86398a3b7b3a7b0a7a085a364a073b063b0535062603251a03260432093b863b870a8b3a793b6a0856084a364a07350624031432042868295608470644031432095b865b8a0b8b5a843a6b5864286b084403163b865a8a3b7b3a743a682a665a3a6b876b863b853a8a3b7b3a787baa6b984b9a9b8a3b8b4a8a9b7a285) = box12077_8_gram24_run64 :=
  run_from_eq row12077Orientation.signs 32 38 0xa64343616150a6306130513060b853a86398a3b7b3a7b0a7a085a364a073b063b0535062603251a03260432093b863b870a8b3a793b6a0856084a364a07350624031432042868295608470644031432095b865b8a0b8b5a843a6b5864286b084403163b865a8a3b7b3a743a682a665a3a6b876b863b853a8a3b7b3a787baa6b984b9a9b8a3b8b4a8a9b7a285 box12077_8_gram24_run0_eq (run_from_eq row12077Orientation.signs 32 6 0xa64343616150a6306130513060b853a86398a3b7b3a7b0a7a085a364a073b063b0535062603251a03260432093b863b870a8b3a793b6a0856084a364a0735062403143204286829560847064 box12077_8_gram24_run32_eq (box12077_8_gram24_run64_eq))

def box12077_8_gram24 : Tree 12 := .close 70 0xa64343616150a6306130513060b853a86398a3b7b3a7b0a7a085a364a073b063b0535062603251a03260432093b863b870a8b3a793b6a0856084a364a07350624031432042868295608470644031432095b865b8a0b8b5a843a6b5864286b084403163b865a8a3b7b3a743a682a665a3a6b876b863b853a8a3b7b3a787baa6b984b9a9b8a3b8b4a8a9b7a285
private theorem box12077_8_gram24_checked : box12077_8_gram24.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box12077_8_gram24_run (by decide +kernel)

private def box12077_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram23_right.bind (run row12077Orientation.signs 7 0xa28575a897ba87baa6b9a9b8a9b7))).map Grid.toRows)
private def box12077_8_gram25_run0 : Option (Grid 12) := box12077_8_gram25_run0Rows.map Grid.ofRows
private theorem box12077_8_gram25_run0_eq : (box12077_8_gram23_right.bind (run row12077Orientation.signs 7 0xa28575a897ba87baa6b9a9b8a9b7)) = box12077_8_gram25_run0 := by decide +kernel

private theorem box12077_8_gram25_run : box12077_8_gram23_right.bind (run row12077Orientation.signs 7 0xa28575a897ba87baa6b9a9b8a9b7) = box12077_8_gram25_run0 :=
  box12077_8_gram25_run0_eq

private def box12077_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram25_run0 0 0 10 11 (-195557695556982) false).map Grid.toRows)
private def box12077_8_gram25_left : Option (Grid 12) := box12077_8_gram25_leftRows.map Grid.ofRows
private theorem box12077_8_gram25_left_eq : splitChild? row12077Orientation.signs box12077_8_gram25_run0 0 0 10 11 (-195557695556982) false = box12077_8_gram25_left := by decide +kernel

private def box12077_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram25_run0 0 0 10 11 (-195557695556982) true).map Grid.toRows)
private def box12077_8_gram25_right : Option (Grid 12) := box12077_8_gram25_rightRows.map Grid.ofRows
private theorem box12077_8_gram25_right_eq : splitChild? row12077Orientation.signs box12077_8_gram25_run0 0 0 10 11 (-195557695556982) true = box12077_8_gram25_right := by decide +kernel

private def box12077_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram25_left.bind (run row12077Orientation.signs 30 0x632121306120321061a921a9619891a7a19791a4a194608491a26032403121303210a19721977295a1949184817397ba87ba84b964b9b4a972a9a9b8))).map Grid.toRows)
private def box12077_8_gram26_run0 : Option (Grid 12) := box12077_8_gram26_run0Rows.map Grid.ofRows
private theorem box12077_8_gram26_run0_eq : (box12077_8_gram25_left.bind (run row12077Orientation.signs 30 0x632121306120321061a921a9619891a7a19791a4a194608491a26032403121303210a19721977295a1949184817397ba87ba84b964b9b4a972a9a9b8)) = box12077_8_gram26_run0 := by decide +kernel

private theorem box12077_8_gram26_run : box12077_8_gram25_left.bind (run row12077Orientation.signs 30 0x632121306120321061a921a9619891a7a19791a4a194608491a26032403121303210a19721977295a1949184817397ba87ba84b964b9b4a972a9a9b8) = box12077_8_gram26_run0 :=
  box12077_8_gram26_run0_eq

def box12077_8_gram26 : Tree 12 := .close 30 0x632121306120321061a921a9619891a7a19791a4a194608491a26032403121303210a19721977295a1949184817397ba87ba84b964b9b4a972a9a9b8
private theorem box12077_8_gram26_checked : box12077_8_gram26.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box12077_8_gram26_run (by decide +kernel)

private def box12077_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram25_right.bind (run row12077Orientation.signs 19 0x41a6a196918661a4a1948194619491748173917297ba87ba74ba84b964b9b4a972a9a9b8a6b8))).map Grid.toRows)
private def box12077_8_gram27_run0 : Option (Grid 12) := box12077_8_gram27_run0Rows.map Grid.ofRows
private theorem box12077_8_gram27_run0_eq : (box12077_8_gram25_right.bind (run row12077Orientation.signs 19 0x41a6a196918661a4a1948194619491748173917297ba87ba74ba84b964b9b4a972a9a9b8a6b8)) = box12077_8_gram27_run0 := by decide +kernel

private theorem box12077_8_gram27_run : box12077_8_gram25_right.bind (run row12077Orientation.signs 19 0x41a6a196918661a4a1948194619491748173917297ba87ba74ba84b964b9b4a972a9a9b8a6b8) = box12077_8_gram27_run0 :=
  box12077_8_gram27_run0_eq

def box12077_8_gram27 : Tree 12 := .close 19 0x41a6a196918661a4a1948194619491748173917297ba87ba74ba84b964b9b4a972a9a9b8a6b8
private theorem box12077_8_gram27_checked : box12077_8_gram27.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box12077_8_gram27_run (by decide +kernel)

def box12077_8_gram25 : Tree 12 := .split 7 0xa28575a897ba87baa6b9a9b8a9b7 10 11 (-195557695556982) box12077_8_gram26 box12077_8_gram27
private theorem box12077_8_gram25_checked : box12077_8_gram25.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram23_right = true :=
  Tree.checkToFrom_split_eq box12077_8_gram25_run box12077_8_gram25_left_eq box12077_8_gram25_right_eq box12077_8_gram26_checked box12077_8_gram27_checked

def box12077_8_gram23 : Tree 12 := .split 9 0x97baa3b7b3a7a9b7a3b774baa9b8a3b8b4a8 8 10 (-103116809605574) box12077_8_gram24 box12077_8_gram25
private theorem box12077_8_gram23_checked : box12077_8_gram23.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box12077_8_gram23_run box12077_8_gram23_left_eq box12077_8_gram23_right_eq box12077_8_gram24_checked box12077_8_gram25_checked

private def box12077_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram22_right.bind (run row12077Orientation.signs 8 0x658282a6a285a6b897baa6b9a9b8a3b7))).map Grid.toRows)
private def box12077_8_gram28_run0 : Option (Grid 12) := box12077_8_gram28_run0Rows.map Grid.ofRows
private theorem box12077_8_gram28_run0_eq : (box12077_8_gram22_right.bind (run row12077Orientation.signs 8 0x658282a6a285a6b897baa6b9a9b8a3b7)) = box12077_8_gram28_run0 := by decide +kernel

private theorem box12077_8_gram28_run : box12077_8_gram22_right.bind (run row12077Orientation.signs 8 0x658282a6a285a6b897baa6b9a9b8a3b7) = box12077_8_gram28_run0 :=
  box12077_8_gram28_run0_eq

private def box12077_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram28_run0 0 0 8 10 (-103116809605574) false).map Grid.toRows)
private def box12077_8_gram28_left : Option (Grid 12) := box12077_8_gram28_leftRows.map Grid.ofRows
private theorem box12077_8_gram28_left_eq : splitChild? row12077Orientation.signs box12077_8_gram28_run0 0 0 8 10 (-103116809605574) false = box12077_8_gram28_left := by decide +kernel

private def box12077_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram28_run0 0 0 8 10 (-103116809605574) true).map Grid.toRows)
private def box12077_8_gram28_right : Option (Grid 12) := box12077_8_gram28_rightRows.map Grid.ofRows
private theorem box12077_8_gram28_right_eq : splitChild? row12077Orientation.signs box12077_8_gram28_run0 0 0 8 10 (-103116809605574) true = box12077_8_gram28_right := by decide +kernel

private def box12077_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram28_left.bind (run row12077Orientation.signs 32 0x105351b25392b192519293829152b1325132927197212130321072a972a832a8a3b7b3a75197219792b682b6b286a376b29582957295a285826551a4b194b173917254b975a995b865b853b876a8b5a875a872a8b3a782a6b586a376a68597ba87bab4a972a9a9b8a6b865a8a285))).map Grid.toRows)
private def box12077_8_gram29_run0 : Option (Grid 12) := box12077_8_gram29_run0Rows.map Grid.ofRows
private theorem box12077_8_gram29_run0_eq : (box12077_8_gram28_left.bind (run row12077Orientation.signs 32 0x105351b25392b192519293829152b1325132927197212130321072a972a832a8a3b7b3a75197219792b682b6b286a376b29582957295a285826551a4b194b173917254b975a995b865b853b876a8b5a875a872a8b3a782a6b586a376a68597ba87bab4a972a9a9b8a6b865a8a285)) = box12077_8_gram29_run0 := by decide +kernel

private def box12077_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram29_run0.bind (run row12077Orientation.signs 23 0x105351b25392b192519293829152b1325132927197212130321072a972a832a8a3b7b3a75197219792b682b6b286))).map Grid.toRows)
private def box12077_8_gram29_run32 : Option (Grid 12) := box12077_8_gram29_run32Rows.map Grid.ofRows
private theorem box12077_8_gram29_run32_eq : (box12077_8_gram29_run0.bind (run row12077Orientation.signs 23 0x105351b25392b192519293829152b1325132927197212130321072a972a832a8a3b7b3a75197219792b682b6b286)) = box12077_8_gram29_run32 := by decide +kernel

private theorem box12077_8_gram29_run : box12077_8_gram28_left.bind (run row12077Orientation.signs 55 0x105351b25392b192519293829152b1325132927197212130321072a972a832a8a3b7b3a75197219792b682b6b286a376b29582957295a285826551a4b194b173917254b975a995b865b853b876a8b5a875a872a8b3a782a6b586a376a68597ba87bab4a972a9a9b8a6b865a8a285) = box12077_8_gram29_run32 :=
  run_from_eq row12077Orientation.signs 32 23 0x105351b25392b192519293829152b1325132927197212130321072a972a832a8a3b7b3a75197219792b682b6b286a376b29582957295a285826551a4b194b173917254b975a995b865b853b876a8b5a875a872a8b3a782a6b586a376a68597ba87bab4a972a9a9b8a6b865a8a285 box12077_8_gram29_run0_eq (box12077_8_gram29_run32_eq)

def box12077_8_gram29 : Tree 12 := .close 55 0x105351b25392b192519293829152b1325132927197212130321072a972a832a8a3b7b3a75197219792b682b6b286a376b29582957295a285826551a4b194b173917254b975a995b865b853b876a8b5a875a872a8b3a782a6b586a376a68597ba87bab4a972a9a9b8a6b865a8a285
private theorem box12077_8_gram29_checked : box12077_8_gram29.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box12077_8_gram29_run (by decide +kernel)

private def box12077_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram28_right.bind (run row12077Orientation.signs 32 0x953293212130321053b832a8a3b7b3a791a721977295a385a285a1947194539291722130321072a972a8a3b7b3a7219792b682b6b286b295829572959385a285826595b865b8b5a875a8b56297ba87ba74bab4a972a9a9b865a853a8))).map Grid.toRows)
private def box12077_8_gram30_run0 : Option (Grid 12) := box12077_8_gram30_run0Rows.map Grid.ofRows
private theorem box12077_8_gram30_run0_eq : (box12077_8_gram28_right.bind (run row12077Orientation.signs 32 0x953293212130321053b832a8a3b7b3a791a721977295a385a285a1947194539291722130321072a972a8a3b7b3a7219792b682b6b286b295829572959385a285826595b865b8b5a875a8b56297ba87ba74bab4a972a9a9b865a853a8)) = box12077_8_gram30_run0 := by decide +kernel

private def box12077_8_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram30_run0.bind (run row12077Orientation.signs 14 0x953293212130321053b832a8a3b7b3a791a721977295a385a285a194))).map Grid.toRows)
private def box12077_8_gram30_run32 : Option (Grid 12) := box12077_8_gram30_run32Rows.map Grid.ofRows
private theorem box12077_8_gram30_run32_eq : (box12077_8_gram30_run0.bind (run row12077Orientation.signs 14 0x953293212130321053b832a8a3b7b3a791a721977295a385a285a194)) = box12077_8_gram30_run32 := by decide +kernel

private theorem box12077_8_gram30_run : box12077_8_gram28_right.bind (run row12077Orientation.signs 46 0x953293212130321053b832a8a3b7b3a791a721977295a385a285a1947194539291722130321072a972a8a3b7b3a7219792b682b6b286b295829572959385a285826595b865b8b5a875a8b56297ba87ba74bab4a972a9a9b865a853a8) = box12077_8_gram30_run32 :=
  run_from_eq row12077Orientation.signs 32 14 0x953293212130321053b832a8a3b7b3a791a721977295a385a285a1947194539291722130321072a972a8a3b7b3a7219792b682b6b286b295829572959385a285826595b865b8b5a875a8b56297ba87ba74bab4a972a9a9b865a853a8 box12077_8_gram30_run0_eq (box12077_8_gram30_run32_eq)

def box12077_8_gram30 : Tree 12 := .close 46 0x953293212130321053b832a8a3b7b3a791a721977295a385a285a1947194539291722130321072a972a8a3b7b3a7219792b682b6b286b295829572959385a285826595b865b8b5a875a8b56297ba87ba74bab4a972a9a9b865a853a8
private theorem box12077_8_gram30_checked : box12077_8_gram30.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box12077_8_gram30_run (by decide +kernel)

def box12077_8_gram28 : Tree 12 := .split 8 0x658282a6a285a6b897baa6b9a9b8a3b7 8 10 (-103116809605574) box12077_8_gram29 box12077_8_gram30
private theorem box12077_8_gram28_checked : box12077_8_gram28.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box12077_8_gram28_run box12077_8_gram28_left_eq box12077_8_gram28_right_eq box12077_8_gram29_checked box12077_8_gram30_checked

def box12077_8_gram22 : Tree 12 := .split 1 0x84a5 10 11 (-184002584813056) box12077_8_gram23 box12077_8_gram28
private theorem box12077_8_gram22_checked : box12077_8_gram22.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box12077_8_gram22_run box12077_8_gram22_left_eq box12077_8_gram22_right_eq box12077_8_gram23_checked box12077_8_gram28_checked

private theorem box12077_8_gram31_run : box12077_8_gram21_right.bind (run row12077Orientation.signs 0 0x0) = box12077_8_gram21_right :=
  run_from_zero row12077Orientation.signs 0 box12077_8_gram21_right

private def box12077_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram21_right 0 0 10 11 (-184002584813056) false).map Grid.toRows)
private def box12077_8_gram31_left : Option (Grid 12) := box12077_8_gram31_leftRows.map Grid.ofRows
private theorem box12077_8_gram31_left_eq : splitChild? row12077Orientation.signs box12077_8_gram21_right 0 0 10 11 (-184002584813056) false = box12077_8_gram31_left := by decide +kernel

private def box12077_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram21_right 0 0 10 11 (-184002584813056) true).map Grid.toRows)
private def box12077_8_gram31_right : Option (Grid 12) := box12077_8_gram31_rightRows.map Grid.ofRows
private theorem box12077_8_gram31_right_eq : splitChild? row12077Orientation.signs box12077_8_gram21_right 0 0 10 11 (-184002584813056) true = box12077_8_gram31_right := by decide +kernel

private def box12077_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram31_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba))).map Grid.toRows)
private def box12077_8_gram32_run0 : Option (Grid 12) := box12077_8_gram32_run0Rows.map Grid.ofRows
private theorem box12077_8_gram32_run0_eq : (box12077_8_gram31_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba)) = box12077_8_gram32_run0 := by decide +kernel

private theorem box12077_8_gram32_run : box12077_8_gram31_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba) = box12077_8_gram32_run0 :=
  box12077_8_gram32_run0_eq

private def box12077_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram32_run0 0 0 8 10 (-80006588117722) false).map Grid.toRows)
private def box12077_8_gram32_left : Option (Grid 12) := box12077_8_gram32_leftRows.map Grid.ofRows
private theorem box12077_8_gram32_left_eq : splitChild? row12077Orientation.signs box12077_8_gram32_run0 0 0 8 10 (-80006588117722) false = box12077_8_gram32_left := by decide +kernel

private def box12077_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram32_run0 0 0 8 10 (-80006588117722) true).map Grid.toRows)
private def box12077_8_gram32_right : Option (Grid 12) := box12077_8_gram32_rightRows.map Grid.ofRows
private theorem box12077_8_gram32_right_eq : splitChild? row12077Orientation.signs box12077_8_gram32_run0 0 0 8 10 (-80006588117722) true = box12077_8_gram32_right := by decide +kernel

private def box12077_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram32_left.bind (run row12077Orientation.signs 6 0x729575a897baa6b9a9b8a285))).map Grid.toRows)
private def box12077_8_gram33_run0 : Option (Grid 12) := box12077_8_gram33_run0Rows.map Grid.ofRows
private theorem box12077_8_gram33_run0_eq : (box12077_8_gram32_left.bind (run row12077Orientation.signs 6 0x729575a897baa6b9a9b8a285)) = box12077_8_gram33_run0 := by decide +kernel

private theorem box12077_8_gram33_run : box12077_8_gram32_left.bind (run row12077Orientation.signs 6 0x729575a897baa6b9a9b8a285) = box12077_8_gram33_run0 :=
  box12077_8_gram33_run0_eq

private def box12077_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram33_run0 0 0 10 11 (-195557695556982) false).map Grid.toRows)
private def box12077_8_gram33_left : Option (Grid 12) := box12077_8_gram33_leftRows.map Grid.ofRows
private theorem box12077_8_gram33_left_eq : splitChild? row12077Orientation.signs box12077_8_gram33_run0 0 0 10 11 (-195557695556982) false = box12077_8_gram33_left := by decide +kernel

private def box12077_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram33_run0 0 0 10 11 (-195557695556982) true).map Grid.toRows)
private def box12077_8_gram33_right : Option (Grid 12) := box12077_8_gram33_rightRows.map Grid.ofRows
private theorem box12077_8_gram33_right_eq : splitChild? row12077Orientation.signs box12077_8_gram33_run0 0 0 10 11 (-195557695556982) true = box12077_8_gram33_right := by decide +kernel

private def box12077_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram33_left.bind (run row12077Orientation.signs 19 0x41a6a196918661a4a1948194619491748173917297ba87ba74ba84b964b9b4a972a9a9b8a6b8))).map Grid.toRows)
private def box12077_8_gram34_run0 : Option (Grid 12) := box12077_8_gram34_run0Rows.map Grid.ofRows
private theorem box12077_8_gram34_run0_eq : (box12077_8_gram33_left.bind (run row12077Orientation.signs 19 0x41a6a196918661a4a1948194619491748173917297ba87ba74ba84b964b9b4a972a9a9b8a6b8)) = box12077_8_gram34_run0 := by decide +kernel

private theorem box12077_8_gram34_run : box12077_8_gram33_left.bind (run row12077Orientation.signs 19 0x41a6a196918661a4a1948194619491748173917297ba87ba74ba84b964b9b4a972a9a9b8a6b8) = box12077_8_gram34_run0 :=
  box12077_8_gram34_run0_eq

def box12077_8_gram34 : Tree 12 := .close 19 0x41a6a196918661a4a1948194619491748173917297ba87ba74ba84b964b9b4a972a9a9b8a6b8
private theorem box12077_8_gram34_checked : box12077_8_gram34.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box12077_8_gram34_run (by decide +kernel)

private def box12077_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram33_right.bind (run row12077Orientation.signs 13 0x719661a4a19461947684917497ba87ba74ba84b964b9b4a9a9b8))).map Grid.toRows)
private def box12077_8_gram35_run0 : Option (Grid 12) := box12077_8_gram35_run0Rows.map Grid.ofRows
private theorem box12077_8_gram35_run0_eq : (box12077_8_gram33_right.bind (run row12077Orientation.signs 13 0x719661a4a19461947684917497ba87ba74ba84b964b9b4a9a9b8)) = box12077_8_gram35_run0 := by decide +kernel

private theorem box12077_8_gram35_run : box12077_8_gram33_right.bind (run row12077Orientation.signs 13 0x719661a4a19461947684917497ba87ba74ba84b964b9b4a9a9b8) = box12077_8_gram35_run0 :=
  box12077_8_gram35_run0_eq

def box12077_8_gram35 : Tree 12 := .close 13 0x719661a4a19461947684917497ba87ba74ba84b964b9b4a9a9b8
private theorem box12077_8_gram35_checked : box12077_8_gram35.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box12077_8_gram35_run (by decide +kernel)

def box12077_8_gram33 : Tree 12 := .split 6 0x729575a897baa6b9a9b8a285 10 11 (-195557695556982) box12077_8_gram34 box12077_8_gram35
private theorem box12077_8_gram33_checked : box12077_8_gram33.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram32_left = true :=
  Tree.checkToFrom_split_eq box12077_8_gram33_run box12077_8_gram33_left_eq box12077_8_gram33_right_eq box12077_8_gram34_checked box12077_8_gram35_checked

private def box12077_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram32_right.bind (run row12077Orientation.signs 6 0x729575a897ba87baa6b9a9b8))).map Grid.toRows)
private def box12077_8_gram36_run0 : Option (Grid 12) := box12077_8_gram36_run0Rows.map Grid.ofRows
private theorem box12077_8_gram36_run0_eq : (box12077_8_gram32_right.bind (run row12077Orientation.signs 6 0x729575a897ba87baa6b9a9b8)) = box12077_8_gram36_run0 := by decide +kernel

private theorem box12077_8_gram36_run : box12077_8_gram32_right.bind (run row12077Orientation.signs 6 0x729575a897ba87baa6b9a9b8) = box12077_8_gram36_run0 :=
  box12077_8_gram36_run0_eq

private def box12077_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram36_run0 0 0 10 11 (-195557695556982) false).map Grid.toRows)
private def box12077_8_gram36_left : Option (Grid 12) := box12077_8_gram36_leftRows.map Grid.ofRows
private theorem box12077_8_gram36_left_eq : splitChild? row12077Orientation.signs box12077_8_gram36_run0 0 0 10 11 (-195557695556982) false = box12077_8_gram36_left := by decide +kernel

private def box12077_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram36_run0 0 0 10 11 (-195557695556982) true).map Grid.toRows)
private def box12077_8_gram36_right : Option (Grid 12) := box12077_8_gram36_rightRows.map Grid.ofRows
private theorem box12077_8_gram36_right_eq : splitChild? row12077Orientation.signs box12077_8_gram36_run0 0 0 10 11 (-195557695556982) true = box12077_8_gram36_right := by decide +kernel

private def box12077_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram36_left.bind (run row12077Orientation.signs 20 0x61b991b8b1a8a197b196819661a4b194a194819461949174917297ba74ba84b964b9b4a9a9b8a6b8))).map Grid.toRows)
private def box12077_8_gram37_run0 : Option (Grid 12) := box12077_8_gram37_run0Rows.map Grid.ofRows
private theorem box12077_8_gram37_run0_eq : (box12077_8_gram36_left.bind (run row12077Orientation.signs 20 0x61b991b8b1a8a197b196819661a4b194a194819461949174917297ba74ba84b964b9b4a9a9b8a6b8)) = box12077_8_gram37_run0 := by decide +kernel

private theorem box12077_8_gram37_run : box12077_8_gram36_left.bind (run row12077Orientation.signs 20 0x61b991b8b1a8a197b196819661a4b194a194819461949174917297ba74ba84b964b9b4a9a9b8a6b8) = box12077_8_gram37_run0 :=
  box12077_8_gram37_run0_eq

def box12077_8_gram37 : Tree 12 := .close 20 0x61b991b8b1a8a197b196819661a4b194a194819461949174917297ba74ba84b964b9b4a9a9b8a6b8
private theorem box12077_8_gram37_checked : box12077_8_gram37.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box12077_8_gram37_run (by decide +kernel)

private def box12077_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram36_right.bind (run row12077Orientation.signs 13 0x719661a4a19461947684917497ba87ba74ba84b964b9b4a9a9b8))).map Grid.toRows)
private def box12077_8_gram38_run0 : Option (Grid 12) := box12077_8_gram38_run0Rows.map Grid.ofRows
private theorem box12077_8_gram38_run0_eq : (box12077_8_gram36_right.bind (run row12077Orientation.signs 13 0x719661a4a19461947684917497ba87ba74ba84b964b9b4a9a9b8)) = box12077_8_gram38_run0 := by decide +kernel

private theorem box12077_8_gram38_run : box12077_8_gram36_right.bind (run row12077Orientation.signs 13 0x719661a4a19461947684917497ba87ba74ba84b964b9b4a9a9b8) = box12077_8_gram38_run0 :=
  box12077_8_gram38_run0_eq

def box12077_8_gram38 : Tree 12 := .close 13 0x719661a4a19461947684917497ba87ba74ba84b964b9b4a9a9b8
private theorem box12077_8_gram38_checked : box12077_8_gram38.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box12077_8_gram38_run (by decide +kernel)

def box12077_8_gram36 : Tree 12 := .split 6 0x729575a897ba87baa6b9a9b8 10 11 (-195557695556982) box12077_8_gram37 box12077_8_gram38
private theorem box12077_8_gram36_checked : box12077_8_gram36.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram32_right = true :=
  Tree.checkToFrom_split_eq box12077_8_gram36_run box12077_8_gram36_left_eq box12077_8_gram36_right_eq box12077_8_gram37_checked box12077_8_gram38_checked

def box12077_8_gram32 : Tree 12 := .split 3 0xa9b797b887ba 8 10 (-80006588117722) box12077_8_gram33 box12077_8_gram36
private theorem box12077_8_gram32_checked : box12077_8_gram32.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram31_left = true :=
  Tree.checkToFrom_split_eq box12077_8_gram32_run box12077_8_gram32_left_eq box12077_8_gram32_right_eq box12077_8_gram33_checked box12077_8_gram36_checked

private def box12077_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram31_right.bind (run row12077Orientation.signs 4 0xa6b887baa6b9a9b8))).map Grid.toRows)
private def box12077_8_gram39_run0 : Option (Grid 12) := box12077_8_gram39_run0Rows.map Grid.ofRows
private theorem box12077_8_gram39_run0_eq : (box12077_8_gram31_right.bind (run row12077Orientation.signs 4 0xa6b887baa6b9a9b8)) = box12077_8_gram39_run0 := by decide +kernel

private theorem box12077_8_gram39_run : box12077_8_gram31_right.bind (run row12077Orientation.signs 4 0xa6b887baa6b9a9b8) = box12077_8_gram39_run0 :=
  box12077_8_gram39_run0_eq

private def box12077_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram39_run0 0 0 8 10 (-80006588117722) false).map Grid.toRows)
private def box12077_8_gram39_left : Option (Grid 12) := box12077_8_gram39_leftRows.map Grid.ofRows
private theorem box12077_8_gram39_left_eq : splitChild? row12077Orientation.signs box12077_8_gram39_run0 0 0 8 10 (-80006588117722) false = box12077_8_gram39_left := by decide +kernel

private def box12077_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram39_run0 0 0 8 10 (-80006588117722) true).map Grid.toRows)
private def box12077_8_gram39_right : Option (Grid 12) := box12077_8_gram39_rightRows.map Grid.ofRows
private theorem box12077_8_gram39_right_eq : splitChild? row12077Orientation.signs box12077_8_gram39_run0 0 0 8 10 (-80006588117722) true = box12077_8_gram39_right := by decide +kernel

private def box12077_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram39_left.bind (run row12077Orientation.signs 31 0xb1a7b194a1947194917491a7a194917272a972a892b682b6b286b2958295a285826595b865b8b5a865a8b5a7658297ba74bab4a9a9b8a6b875a882a6a285))).map Grid.toRows)
private def box12077_8_gram40_run0 : Option (Grid 12) := box12077_8_gram40_run0Rows.map Grid.ofRows
private theorem box12077_8_gram40_run0_eq : (box12077_8_gram39_left.bind (run row12077Orientation.signs 31 0xb1a7b194a1947194917491a7a194917272a972a892b682b6b286b2958295a285826595b865b8b5a865a8b5a7658297ba74bab4a9a9b8a6b875a882a6a285)) = box12077_8_gram40_run0 := by decide +kernel

private theorem box12077_8_gram40_run : box12077_8_gram39_left.bind (run row12077Orientation.signs 31 0xb1a7b194a1947194917491a7a194917272a972a892b682b6b286b2958295a285826595b865b8b5a865a8b5a7658297ba74bab4a9a9b8a6b875a882a6a285) = box12077_8_gram40_run0 :=
  box12077_8_gram40_run0_eq

def box12077_8_gram40 : Tree 12 := .close 31 0xb1a7b194a1947194917491a7a194917272a972a892b682b6b286b2958295a285826595b865b8b5a865a8b5a7658297ba74bab4a9a9b8a6b875a882a6a285
private theorem box12077_8_gram40_checked : box12077_8_gram40.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram39_left = true :=
  Tree.checkToFrom_close_eq box12077_8_gram40_run (by decide +kernel)

private def box12077_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram39_right.bind (run row12077Orientation.signs 30 0xb1a7b1a6b1a4a194719491a7a1949172613092b6b286b2958295729595b8b5a875a863a8b5a7a38787a682a697ba87ba74bab4a9a9b8a6b876a875a8))).map Grid.toRows)
private def box12077_8_gram41_run0 : Option (Grid 12) := box12077_8_gram41_run0Rows.map Grid.ofRows
private theorem box12077_8_gram41_run0_eq : (box12077_8_gram39_right.bind (run row12077Orientation.signs 30 0xb1a7b1a6b1a4a194719491a7a1949172613092b6b286b2958295729595b8b5a875a863a8b5a7a38787a682a697ba87ba74bab4a9a9b8a6b876a875a8)) = box12077_8_gram41_run0 := by decide +kernel

private theorem box12077_8_gram41_run : box12077_8_gram39_right.bind (run row12077Orientation.signs 30 0xb1a7b1a6b1a4a194719491a7a1949172613092b6b286b2958295729595b8b5a875a863a8b5a7a38787a682a697ba87ba74bab4a9a9b8a6b876a875a8) = box12077_8_gram41_run0 :=
  box12077_8_gram41_run0_eq

def box12077_8_gram41 : Tree 12 := .close 30 0xb1a7b1a6b1a4a194719491a7a1949172613092b6b286b2958295729595b8b5a875a863a8b5a7a38787a682a697ba87ba74bab4a9a9b8a6b876a875a8
private theorem box12077_8_gram41_checked : box12077_8_gram41.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box12077_8_gram41_run (by decide +kernel)

def box12077_8_gram39 : Tree 12 := .split 4 0xa6b887baa6b9a9b8 8 10 (-80006588117722) box12077_8_gram40 box12077_8_gram41
private theorem box12077_8_gram39_checked : box12077_8_gram39.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram31_right = true :=
  Tree.checkToFrom_split_eq box12077_8_gram39_run box12077_8_gram39_left_eq box12077_8_gram39_right_eq box12077_8_gram40_checked box12077_8_gram41_checked

def box12077_8_gram31 : Tree 12 := .split 0 0x0 10 11 (-184002584813056) box12077_8_gram32 box12077_8_gram39
private theorem box12077_8_gram31_checked : box12077_8_gram31.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box12077_8_gram31_run box12077_8_gram31_left_eq box12077_8_gram31_right_eq box12077_8_gram32_checked box12077_8_gram39_checked

def box12077_8_gram21 : Tree 12 := .split 0 0x0 8 10 (-91561698861648) box12077_8_gram22 box12077_8_gram31
private theorem box12077_8_gram21_checked : box12077_8_gram21.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box12077_8_gram21_run box12077_8_gram21_left_eq box12077_8_gram21_right_eq box12077_8_gram22_checked box12077_8_gram31_checked

private def box12077_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram20_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8))).map Grid.toRows)
private def box12077_8_gram42_run0 : Option (Grid 12) := box12077_8_gram42_run0Rows.map Grid.ofRows
private theorem box12077_8_gram42_run0_eq : (box12077_8_gram20_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8)) = box12077_8_gram42_run0 := by decide +kernel

private theorem box12077_8_gram42_run : box12077_8_gram20_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8) = box12077_8_gram42_run0 :=
  box12077_8_gram42_run0_eq

private def box12077_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram42_run0 0 0 8 10 (-91561698861648) false).map Grid.toRows)
private def box12077_8_gram42_left : Option (Grid 12) := box12077_8_gram42_leftRows.map Grid.ofRows
private theorem box12077_8_gram42_left_eq : splitChild? row12077Orientation.signs box12077_8_gram42_run0 0 0 8 10 (-91561698861648) false = box12077_8_gram42_left := by decide +kernel

private def box12077_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram42_run0 0 0 8 10 (-91561698861648) true).map Grid.toRows)
private def box12077_8_gram42_right : Option (Grid 12) := box12077_8_gram42_rightRows.map Grid.ofRows
private theorem box12077_8_gram42_right_eq : splitChild? row12077Orientation.signs box12077_8_gram42_run0 0 0 8 10 (-91561698861648) true = box12077_8_gram42_right := by decide +kernel

private def box12077_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram42_left.bind (run row12077Orientation.signs 10 0xb8a5b5a8b56265a86582a6b8b2a882a6a685a285))).map Grid.toRows)
private def box12077_8_gram43_run0 : Option (Grid 12) := box12077_8_gram43_run0Rows.map Grid.ofRows
private theorem box12077_8_gram43_run0_eq : (box12077_8_gram42_left.bind (run row12077Orientation.signs 10 0xb8a5b5a8b56265a86582a6b8b2a882a6a685a285)) = box12077_8_gram43_run0 := by decide +kernel

private theorem box12077_8_gram43_run : box12077_8_gram42_left.bind (run row12077Orientation.signs 10 0xb8a5b5a8b56265a86582a6b8b2a882a6a685a285) = box12077_8_gram43_run0 :=
  box12077_8_gram43_run0_eq

def box12077_8_gram43 : Tree 12 := .close 10 0xb8a5b5a8b56265a86582a6b8b2a882a6a685a285
private theorem box12077_8_gram43_checked : box12077_8_gram43.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram42_left = true :=
  Tree.checkToFrom_close_eq box12077_8_gram43_run (by decide +kernel)

private def box12077_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram42_right.bind (run row12077Orientation.signs 32 0xa1b991b8b1a8b1a791a781a7a19491a7b1a4a19491a7a194917272a972a892b6a285b17397ba87bab4a9a9b8a2b8b3a782b6b286b2958295ba8595b8b5a8b56265a8b586b286a685658282a6a376a6b8a286a685))).map Grid.toRows)
private def box12077_8_gram44_run0 : Option (Grid 12) := box12077_8_gram44_run0Rows.map Grid.ofRows
private theorem box12077_8_gram44_run0_eq : (box12077_8_gram42_right.bind (run row12077Orientation.signs 32 0xa1b991b8b1a8b1a791a781a7a19491a7b1a4a19491a7a194917272a972a892b6a285b17397ba87bab4a9a9b8a2b8b3a782b6b286b2958295ba8595b8b5a8b56265a8b586b286a685658282a6a376a6b8a286a685)) = box12077_8_gram44_run0 := by decide +kernel

private def box12077_8_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram44_run0.bind (run row12077Orientation.signs 10 0xa1b991b8b1a8b1a791a781a7a19491a7b1a4a194))).map Grid.toRows)
private def box12077_8_gram44_run32 : Option (Grid 12) := box12077_8_gram44_run32Rows.map Grid.ofRows
private theorem box12077_8_gram44_run32_eq : (box12077_8_gram44_run0.bind (run row12077Orientation.signs 10 0xa1b991b8b1a8b1a791a781a7a19491a7b1a4a194)) = box12077_8_gram44_run32 := by decide +kernel

private theorem box12077_8_gram44_run : box12077_8_gram42_right.bind (run row12077Orientation.signs 42 0xa1b991b8b1a8b1a791a781a7a19491a7b1a4a19491a7a194917272a972a892b6a285b17397ba87bab4a9a9b8a2b8b3a782b6b286b2958295ba8595b8b5a8b56265a8b586b286a685658282a6a376a6b8a286a685) = box12077_8_gram44_run32 :=
  run_from_eq row12077Orientation.signs 32 10 0xa1b991b8b1a8b1a791a781a7a19491a7b1a4a19491a7a194917272a972a892b6a285b17397ba87bab4a9a9b8a2b8b3a782b6b286b2958295ba8595b8b5a8b56265a8b586b286a685658282a6a376a6b8a286a685 box12077_8_gram44_run0_eq (box12077_8_gram44_run32_eq)

def box12077_8_gram44 : Tree 12 := .close 42 0xa1b991b8b1a8b1a791a781a7a19491a7b1a4a19491a7a194917272a972a892b6a285b17397ba87bab4a9a9b8a2b8b3a782b6b286b2958295ba8595b8b5a8b56265a8b586b286a685658282a6a376a6b8a286a685
private theorem box12077_8_gram44_checked : box12077_8_gram44.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box12077_8_gram44_run (by decide +kernel)

def box12077_8_gram42 : Tree 12 := .split 3 0xa6b8a6b9a9b8 8 10 (-91561698861648) box12077_8_gram43 box12077_8_gram44
private theorem box12077_8_gram42_checked : box12077_8_gram42.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box12077_8_gram42_run box12077_8_gram42_left_eq box12077_8_gram42_right_eq box12077_8_gram43_checked box12077_8_gram44_checked

def box12077_8_gram20 : Tree 12 := .split 1 0xa285 10 11 (-160892363325204) box12077_8_gram21 box12077_8_gram42
theorem box12077_8_gram20_checked : box12077_8_gram20.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box12077_8_gram20_run box12077_8_gram20_left_eq box12077_8_gram20_right_eq box12077_8_gram21_checked box12077_8_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
