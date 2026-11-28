module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box15.Bounds

/-! # Gram checks for row 8291 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8291_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram22_left.bind (run row8291Orientation.signs 5 0x70317143904132404310))).map Grid.toRows)
private def box8291_15_gram23_run0 : Option (Grid 12) := box8291_15_gram23_run0Rows.map Grid.ofRows
private theorem box8291_15_gram23_run0_eq : (box8291_15_gram22_left.bind (run row8291Orientation.signs 5 0x70317143904132404310)) = box8291_15_gram23_run0 := by decide +kernel

private theorem box8291_15_gram23_run : box8291_15_gram22_left.bind (run row8291Orientation.signs 5 0x70317143904132404310) = box8291_15_gram23_run0 :=
  box8291_15_gram23_run0_eq

private def box8291_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram23_run0 0 0 0 6 (136711083994814) false).map Grid.toRows)
private def box8291_15_gram23_left : Option (Grid 12) := box8291_15_gram23_leftRows.map Grid.ofRows
private theorem box8291_15_gram23_left_eq : splitChild? row8291Orientation.signs box8291_15_gram23_run0 0 0 0 6 (136711083994814) false = box8291_15_gram23_left := by decide +kernel

private def box8291_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram23_run0 0 0 0 6 (136711083994814) true).map Grid.toRows)
private def box8291_15_gram23_right : Option (Grid 12) := box8291_15_gram23_rightRows.map Grid.ofRows
private theorem box8291_15_gram23_right_eq : splitChild? row8291Orientation.signs box8291_15_gram23_run0 0 0 0 6 (136711083994814) true = box8291_15_gram23_right := by decide +kernel

private def box8291_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram23_left.bind (run row8291Orientation.signs 8 0x80a6a064a09890649084806480968062))).map Grid.toRows)
private def box8291_15_gram24_run0 : Option (Grid 12) := box8291_15_gram24_run0Rows.map Grid.ofRows
private theorem box8291_15_gram24_run0_eq : (box8291_15_gram23_left.bind (run row8291Orientation.signs 8 0x80a6a064a09890649084806480968062)) = box8291_15_gram24_run0 := by decide +kernel

private theorem box8291_15_gram24_run : box8291_15_gram23_left.bind (run row8291Orientation.signs 8 0x80a6a064a09890649084806480968062) = box8291_15_gram24_run0 :=
  box8291_15_gram24_run0_eq

private def box8291_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram24_run0 0 0 0 4 (42046337152516) false).map Grid.toRows)
private def box8291_15_gram24_left : Option (Grid 12) := box8291_15_gram24_leftRows.map Grid.ofRows
private theorem box8291_15_gram24_left_eq : splitChild? row8291Orientation.signs box8291_15_gram24_run0 0 0 0 4 (42046337152516) false = box8291_15_gram24_left := by decide +kernel

private def box8291_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram24_run0 0 0 0 4 (42046337152516) true).map Grid.toRows)
private def box8291_15_gram24_right : Option (Grid 12) := box8291_15_gram24_rightRows.map Grid.ofRows
private theorem box8291_15_gram24_right_eq : splitChild? row8291Orientation.signs box8291_15_gram24_run0 0 0 0 4 (42046337152516) true = box8291_15_gram24_right := by decide +kernel

private def box8291_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram24_left.bind (run row8291Orientation.signs 32 0x32b7b38772a6a2b572b5b2a5b274a764b342ba80b4807240723087a974a974b8b08780a6a076b2a5a76470647043b042ba80b480a74076407540b24087a974a974b8b487b087b2a5b042ba80b480a740b24087a9b087a7647064b073704354a0a740764074b8706487a976a9a28650a2a74082407698b09880a67096a28690a4a06470434260824032404310))).map Grid.toRows)
private def box8291_15_gram25_run0 : Option (Grid 12) := box8291_15_gram25_run0Rows.map Grid.ofRows
private theorem box8291_15_gram25_run0_eq : (box8291_15_gram24_left.bind (run row8291Orientation.signs 32 0x32b7b38772a6a2b572b5b2a5b274a764b342ba80b4807240723087a974a974b8b08780a6a076b2a5a76470647043b042ba80b480a74076407540b24087a974a974b8b487b087b2a5b042ba80b480a740b24087a9b087a7647064b073704354a0a740764074b8706487a976a9a28650a2a74082407698b09880a67096a28690a4a06470434260824032404310)) = box8291_15_gram25_run0 := by decide +kernel

private def box8291_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram25_run0.bind (run row8291Orientation.signs 32 0x32b7b38772a6a2b572b5b2a5b274a764b342ba80b4807240723087a974a974b8b08780a6a076b2a5a76470647043b042ba80b480a74076407540b24087a974a974b8b487b087b2a5b042ba80))).map Grid.toRows)
private def box8291_15_gram25_run32 : Option (Grid 12) := box8291_15_gram25_run32Rows.map Grid.ofRows
private theorem box8291_15_gram25_run32_eq : (box8291_15_gram25_run0.bind (run row8291Orientation.signs 32 0x32b7b38772a6a2b572b5b2a5b274a764b342ba80b4807240723087a974a974b8b08780a6a076b2a5a76470647043b042ba80b480a74076407540b24087a974a974b8b487b087b2a5b042ba80)) = box8291_15_gram25_run32 := by decide +kernel

private def box8291_15_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram25_run32.bind (run row8291Orientation.signs 6 0x32b7b38772a6a2b572b5b2a5))).map Grid.toRows)
private def box8291_15_gram25_run64 : Option (Grid 12) := box8291_15_gram25_run64Rows.map Grid.ofRows
private theorem box8291_15_gram25_run64_eq : (box8291_15_gram25_run32.bind (run row8291Orientation.signs 6 0x32b7b38772a6a2b572b5b2a5)) = box8291_15_gram25_run64 := by decide +kernel

private theorem box8291_15_gram25_run : box8291_15_gram24_left.bind (run row8291Orientation.signs 70 0x32b7b38772a6a2b572b5b2a5b274a764b342ba80b4807240723087a974a974b8b08780a6a076b2a5a76470647043b042ba80b480a74076407540b24087a974a974b8b487b087b2a5b042ba80b480a740b24087a9b087a7647064b073704354a0a740764074b8706487a976a9a28650a2a74082407698b09880a67096a28690a4a06470434260824032404310) = box8291_15_gram25_run64 :=
  run_from_eq row8291Orientation.signs 32 38 0x32b7b38772a6a2b572b5b2a5b274a764b342ba80b4807240723087a974a974b8b08780a6a076b2a5a76470647043b042ba80b480a74076407540b24087a974a974b8b487b087b2a5b042ba80b480a740b24087a9b087a7647064b073704354a0a740764074b8706487a976a9a28650a2a74082407698b09880a67096a28690a4a06470434260824032404310 box8291_15_gram25_run0_eq (run_from_eq row8291Orientation.signs 32 6 0x32b7b38772a6a2b572b5b2a5b274a764b342ba80b4807240723087a974a974b8b08780a6a076b2a5a76470647043b042ba80b480a74076407540b24087a974a974b8b487b087b2a5b042ba80 box8291_15_gram25_run32_eq (box8291_15_gram25_run64_eq))

def box8291_15_gram25 : Tree 12 := .close 70 0x32b7b38772a6a2b572b5b2a5b274a764b342ba80b4807240723087a974a974b8b08780a6a076b2a5a76470647043b042ba80b480a74076407540b24087a974a974b8b487b087b2a5b042ba80b480a740b24087a9b087a7647064b073704354a0a740764074b8706487a976a9a28650a2a74082407698b09880a67096a28690a4a06470434260824032404310
private theorem box8291_15_gram25_checked : box8291_15_gram25.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box8291_15_gram25_run (by decide +kernel)

private def box8291_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram24_right.bind (run row8291Orientation.signs 32 0x70547043506254a07560652075b874b865a850a885b7a0766074704385a07640754087a976a974a974b854a250a2a0417690a7808740a286829470435042926180418240a14021404310))).map Grid.toRows)
private def box8291_15_gram26_run0 : Option (Grid 12) := box8291_15_gram26_run0Rows.map Grid.ofRows
private theorem box8291_15_gram26_run0_eq : (box8291_15_gram24_right.bind (run row8291Orientation.signs 32 0x70547043506254a07560652075b874b865a850a885b7a0766074704385a07640754087a976a974a974b854a250a2a0417690a7808740a286829470435042926180418240a14021404310)) = box8291_15_gram26_run0 := by decide +kernel

private def box8291_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram26_run0.bind (run row8291Orientation.signs 5 0x70547043506254a07560))).map Grid.toRows)
private def box8291_15_gram26_run32 : Option (Grid 12) := box8291_15_gram26_run32Rows.map Grid.ofRows
private theorem box8291_15_gram26_run32_eq : (box8291_15_gram26_run0.bind (run row8291Orientation.signs 5 0x70547043506254a07560)) = box8291_15_gram26_run32 := by decide +kernel

private theorem box8291_15_gram26_run : box8291_15_gram24_right.bind (run row8291Orientation.signs 37 0x70547043506254a07560652075b874b865a850a885b7a0766074704385a07640754087a976a974a974b854a250a2a0417690a7808740a286829470435042926180418240a14021404310) = box8291_15_gram26_run32 :=
  run_from_eq row8291Orientation.signs 32 5 0x70547043506254a07560652075b874b865a850a885b7a0766074704385a07640754087a976a974a974b854a250a2a0417690a7808740a286829470435042926180418240a14021404310 box8291_15_gram26_run0_eq (box8291_15_gram26_run32_eq)

def box8291_15_gram26 : Tree 12 := .close 37 0x70547043506254a07560652075b874b865a850a885b7a0766074704385a07640754087a976a974a974b854a250a2a0417690a7808740a286829470435042926180418240a14021404310
private theorem box8291_15_gram26_checked : box8291_15_gram26.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box8291_15_gram26_run (by decide +kernel)

def box8291_15_gram24 : Tree 12 := .split 8 0x80a6a064a09890649084806480968062 0 4 (42046337152516) box8291_15_gram25 box8291_15_gram26
private theorem box8291_15_gram24_checked : box8291_15_gram24.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box8291_15_gram24_run box8291_15_gram24_left_eq box8291_15_gram24_right_eq box8291_15_gram25_checked box8291_15_gram26_checked

private def box8291_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram23_right.bind (run row8291Orientation.signs 6 0x829692609084532080a6a064))).map Grid.toRows)
private def box8291_15_gram27_run0 : Option (Grid 12) := box8291_15_gram27_run0Rows.map Grid.ofRows
private theorem box8291_15_gram27_run0_eq : (box8291_15_gram23_right.bind (run row8291Orientation.signs 6 0x829692609084532080a6a064)) = box8291_15_gram27_run0 := by decide +kernel

private theorem box8291_15_gram27_run : box8291_15_gram23_right.bind (run row8291Orientation.signs 6 0x829692609084532080a6a064) = box8291_15_gram27_run0 :=
  box8291_15_gram27_run0_eq

private def box8291_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram27_run0 0 0 0 4 (42046337152516) false).map Grid.toRows)
private def box8291_15_gram27_left : Option (Grid 12) := box8291_15_gram27_leftRows.map Grid.ofRows
private theorem box8291_15_gram27_left_eq : splitChild? row8291Orientation.signs box8291_15_gram27_run0 0 0 0 4 (42046337152516) false = box8291_15_gram27_left := by decide +kernel

private def box8291_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram27_run0 0 0 0 4 (42046337152516) true).map Grid.toRows)
private def box8291_15_gram27_right : Option (Grid 12) := box8291_15_gram27_rightRows.map Grid.ofRows
private theorem box8291_15_gram27_right_eq : splitChild? row8291Orientation.signs box8291_15_gram27_run0 0 0 0 4 (42046337152516) true = box8291_15_gram27_right := by decide +kernel

private def box8291_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram27_left.bind (run row8291Orientation.signs 8 0xa2868240806282407043904180414310))).map Grid.toRows)
private def box8291_15_gram28_run0 : Option (Grid 12) := box8291_15_gram28_run0Rows.map Grid.ofRows
private theorem box8291_15_gram28_run0_eq : (box8291_15_gram27_left.bind (run row8291Orientation.signs 8 0xa2868240806282407043904180414310)) = box8291_15_gram28_run0 := by decide +kernel

private theorem box8291_15_gram28_run : box8291_15_gram27_left.bind (run row8291Orientation.signs 8 0xa2868240806282407043904180414310) = box8291_15_gram28_run0 :=
  box8291_15_gram28_run0_eq

private def box8291_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram28_run0 0 0 0 6 (147394555198935) false).map Grid.toRows)
private def box8291_15_gram28_left : Option (Grid 12) := box8291_15_gram28_leftRows.map Grid.ofRows
private theorem box8291_15_gram28_left_eq : splitChild? row8291Orientation.signs box8291_15_gram28_run0 0 0 0 6 (147394555198935) false = box8291_15_gram28_left := by decide +kernel

private def box8291_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram28_run0 0 0 0 6 (147394555198935) true).map Grid.toRows)
private def box8291_15_gram28_right : Option (Grid 12) := box8291_15_gram28_rightRows.map Grid.ofRows
private theorem box8291_15_gram28_right_eq : splitChild? row8291Orientation.signs box8291_15_gram28_run0 0 0 0 6 (147394555198935) true = box8291_15_gram28_right := by decide +kernel

private def box8291_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram28_left.bind (run row8291Orientation.signs 22 0x7054506275b865a885b785a054a0754087a950a254a0a78080a6a286a06450a28240a0989064806450424260))).map Grid.toRows)
private def box8291_15_gram29_run0 : Option (Grid 12) := box8291_15_gram29_run0Rows.map Grid.ofRows
private theorem box8291_15_gram29_run0_eq : (box8291_15_gram28_left.bind (run row8291Orientation.signs 22 0x7054506275b865a885b785a054a0754087a950a254a0a78080a6a286a06450a28240a0989064806450424260)) = box8291_15_gram29_run0 := by decide +kernel

private theorem box8291_15_gram29_run : box8291_15_gram28_left.bind (run row8291Orientation.signs 22 0x7054506275b865a885b785a054a0754087a950a254a0a78080a6a286a06450a28240a0989064806450424260) = box8291_15_gram29_run0 :=
  box8291_15_gram29_run0_eq

def box8291_15_gram29 : Tree 12 := .close 22 0x7054506275b865a885b785a054a0754087a950a254a0a78080a6a286a06450a28240a0989064806450424260
private theorem box8291_15_gram29_checked : box8291_15_gram29.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box8291_15_gram29_run (by decide +kernel)

private def box8291_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram28_right.bind (run row8291Orientation.signs 32 0xa286b2a542a582647054b07354a250a28062b052b342a04275408240a286b2a542a58294705454a250a28062a0425042a28642a5829475408240a28642a5829454a250a2806282403240a28642a582948240a28642a58294a0948062a28642a582948240a28642a58294a28642a5829480628240a28642a58240a28690848062824080a6a0648062))).map Grid.toRows)
private def box8291_15_gram30_run0 : Option (Grid 12) := box8291_15_gram30_run0Rows.map Grid.ofRows
private theorem box8291_15_gram30_run0_eq : (box8291_15_gram28_right.bind (run row8291Orientation.signs 32 0xa286b2a542a582647054b07354a250a28062b052b342a04275408240a286b2a542a58294705454a250a28062a0425042a28642a5829475408240a28642a5829454a250a2806282403240a28642a582948240a28642a58294a0948062a28642a582948240a28642a58294a28642a5829480628240a28642a58240a28690848062824080a6a0648062)) = box8291_15_gram30_run0 := by decide +kernel

private def box8291_15_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram30_run0.bind (run row8291Orientation.signs 32 0xa286b2a542a582647054b07354a250a28062b052b342a04275408240a286b2a542a58294705454a250a28062a0425042a28642a5829475408240a28642a5829454a250a280628240))).map Grid.toRows)
private def box8291_15_gram30_run32 : Option (Grid 12) := box8291_15_gram30_run32Rows.map Grid.ofRows
private theorem box8291_15_gram30_run32_eq : (box8291_15_gram30_run0.bind (run row8291Orientation.signs 32 0xa286b2a542a582647054b07354a250a28062b052b342a04275408240a286b2a542a58294705454a250a28062a0425042a28642a5829475408240a28642a5829454a250a280628240)) = box8291_15_gram30_run32 := by decide +kernel

private def box8291_15_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram30_run32.bind (run row8291Orientation.signs 4 0xa286b2a542a58264))).map Grid.toRows)
private def box8291_15_gram30_run64 : Option (Grid 12) := box8291_15_gram30_run64Rows.map Grid.ofRows
private theorem box8291_15_gram30_run64_eq : (box8291_15_gram30_run32.bind (run row8291Orientation.signs 4 0xa286b2a542a58264)) = box8291_15_gram30_run64 := by decide +kernel

private theorem box8291_15_gram30_run : box8291_15_gram28_right.bind (run row8291Orientation.signs 68 0xa286b2a542a582647054b07354a250a28062b052b342a04275408240a286b2a542a58294705454a250a28062a0425042a28642a5829475408240a28642a5829454a250a2806282403240a28642a582948240a28642a58294a0948062a28642a582948240a28642a58294a28642a5829480628240a28642a58240a28690848062824080a6a0648062) = box8291_15_gram30_run64 :=
  run_from_eq row8291Orientation.signs 32 36 0xa286b2a542a582647054b07354a250a28062b052b342a04275408240a286b2a542a58294705454a250a28062a0425042a28642a5829475408240a28642a5829454a250a2806282403240a28642a582948240a28642a58294a0948062a28642a582948240a28642a58294a28642a5829480628240a28642a58240a28690848062824080a6a0648062 box8291_15_gram30_run0_eq (run_from_eq row8291Orientation.signs 32 4 0xa286b2a542a582647054b07354a250a28062b052b342a04275408240a286b2a542a58294705454a250a28062a0425042a28642a5829475408240a28642a5829454a250a280628240 box8291_15_gram30_run32_eq (box8291_15_gram30_run64_eq))

private def box8291_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram30_run64 0 0 0 4 (35961354553059) false).map Grid.toRows)
private def box8291_15_gram30_left : Option (Grid 12) := box8291_15_gram30_leftRows.map Grid.ofRows
private theorem box8291_15_gram30_left_eq : splitChild? row8291Orientation.signs box8291_15_gram30_run64 0 0 0 4 (35961354553059) false = box8291_15_gram30_left := by decide +kernel

private def box8291_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram30_run64 0 0 0 4 (35961354553059) true).map Grid.toRows)
private def box8291_15_gram30_right : Option (Grid 12) := box8291_15_gram30_rightRows.map Grid.ofRows
private theorem box8291_15_gram30_right_eq : splitChild? row8291Orientation.signs box8291_15_gram30_run64 0 0 0 4 (35961354553059) true = box8291_15_gram30_right := by decide +kernel

private def box8291_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram30_left.bind (run row8291Orientation.signs 31 0x80b550b4b074b054704354a28062504285a054a0b480854082404320a28642a550a48264b073704354a250a28062b052b342a0425042b480824032404310))).map Grid.toRows)
private def box8291_15_gram31_run0 : Option (Grid 12) := box8291_15_gram31_run0Rows.map Grid.ofRows
private theorem box8291_15_gram31_run0_eq : (box8291_15_gram30_left.bind (run row8291Orientation.signs 31 0x80b550b4b074b054704354a28062504285a054a0b480854082404320a28642a550a48264b073704354a250a28062b052b342a0425042b480824032404310)) = box8291_15_gram31_run0 := by decide +kernel

private theorem box8291_15_gram31_run : box8291_15_gram30_left.bind (run row8291Orientation.signs 31 0x80b550b4b074b054704354a28062504285a054a0b480854082404320a28642a550a48264b073704354a250a28062b052b342a0425042b480824032404310) = box8291_15_gram31_run0 :=
  box8291_15_gram31_run0_eq

def box8291_15_gram31 : Tree 12 := .close 31 0x80b550b4b074b054704354a28062504285a054a0b480854082404320a28642a550a48264b073704354a250a28062b052b342a0425042b480824032404310
private theorem box8291_15_gram31_checked : box8291_15_gram31.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box8291_15_gram31_run (by decide +kernel)

private def box8291_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram30_right.bind (run row8291Orientation.signs 17 0x7452743254a07240324042a55074a064725475437243704354a2a042504253404310))).map Grid.toRows)
private def box8291_15_gram32_run0 : Option (Grid 12) := box8291_15_gram32_run0Rows.map Grid.ofRows
private theorem box8291_15_gram32_run0_eq : (box8291_15_gram30_right.bind (run row8291Orientation.signs 17 0x7452743254a07240324042a55074a064725475437243704354a2a042504253404310)) = box8291_15_gram32_run0 := by decide +kernel

private theorem box8291_15_gram32_run : box8291_15_gram30_right.bind (run row8291Orientation.signs 17 0x7452743254a07240324042a55074a064725475437243704354a2a042504253404310) = box8291_15_gram32_run0 :=
  box8291_15_gram32_run0_eq

def box8291_15_gram32 : Tree 12 := .close 17 0x7452743254a07240324042a55074a064725475437243704354a2a042504253404310
private theorem box8291_15_gram32_checked : box8291_15_gram32.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box8291_15_gram32_run (by decide +kernel)

def box8291_15_gram30 : Tree 12 := .split 68 0xa286b2a542a582647054b07354a250a28062b052b342a04275408240a286b2a542a58294705454a250a28062a0425042a28642a5829475408240a28642a5829454a250a2806282403240a28642a582948240a28642a58294a0948062a28642a582948240a28642a58294a28642a5829480628240a28642a58240a28690848062824080a6a0648062 0 4 (35961354553059) box8291_15_gram31 box8291_15_gram32
private theorem box8291_15_gram30_checked : box8291_15_gram30.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box8291_15_gram30_run box8291_15_gram30_left_eq box8291_15_gram30_right_eq box8291_15_gram31_checked box8291_15_gram32_checked

def box8291_15_gram28 : Tree 12 := .split 8 0xa2868240806282407043904180414310 0 6 (147394555198935) box8291_15_gram29 box8291_15_gram30
private theorem box8291_15_gram28_checked : box8291_15_gram28.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box8291_15_gram28_run box8291_15_gram28_left_eq box8291_15_gram28_right_eq box8291_15_gram29_checked box8291_15_gram30_checked

private def box8291_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram27_right.bind (run row8291Orientation.signs 32 0x87a9b387a286a0945074b243b043b052b3429042b4807540824042a55074b243b04354a250a2a792b052b342b480754087a9b387a2869286a0945074b243b04354a250a2a792b052b3429042b480754082407240324087a9b38742a5a0945074b243b04354a250a2a7928062b052b3429042754087a9b487b387a2869286a0945074b24354a250a2a7929042754082407240324087a9b097b487b38742a5a09450a2a792904287a9a2869286a0945074a79280629042754053408240724042a5507454a250a28062a2869286a09482408062824083a68062a340723080a68296b374a06470439261634021404310))).map Grid.toRows)
private def box8291_15_gram33_run0 : Option (Grid 12) := box8291_15_gram33_run0Rows.map Grid.ofRows
private theorem box8291_15_gram33_run0_eq : (box8291_15_gram27_right.bind (run row8291Orientation.signs 32 0x87a9b387a286a0945074b243b043b052b3429042b4807540824042a55074b243b04354a250a2a792b052b342b480754087a9b387a2869286a0945074b243b04354a250a2a792b052b3429042b480754082407240324087a9b38742a5a0945074b243b04354a250a2a7928062b052b3429042754087a9b487b387a2869286a0945074b24354a250a2a7929042754082407240324087a9b097b487b38742a5a09450a2a792904287a9a2869286a0945074a79280629042754053408240724042a5507454a250a28062a2869286a09482408062824083a68062a340723080a68296b374a06470439261634021404310)) = box8291_15_gram33_run0 := by decide +kernel

private def box8291_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram33_run0.bind (run row8291Orientation.signs 32 0x87a9b387a286a0945074b243b043b052b3429042b4807540824042a55074b243b04354a250a2a792b052b342b480754087a9b387a2869286a0945074b243b04354a250a2a792b052b3429042b480754082407240324087a9b38742a5a0945074b243b04354a250a2a7928062b052b3429042754087a9b487b387a2869286a0945074b24354a250a2a7929042754082407240324087a9b097b487b38742a5a09450a2a792904287a9a2869286a094))).map Grid.toRows)
private def box8291_15_gram33_run32 : Option (Grid 12) := box8291_15_gram33_run32Rows.map Grid.ofRows
private theorem box8291_15_gram33_run32_eq : (box8291_15_gram33_run0.bind (run row8291Orientation.signs 32 0x87a9b387a286a0945074b243b043b052b3429042b4807540824042a55074b243b04354a250a2a792b052b342b480754087a9b387a2869286a0945074b243b04354a250a2a792b052b3429042b480754082407240324087a9b38742a5a0945074b243b04354a250a2a7928062b052b3429042754087a9b487b387a2869286a0945074b24354a250a2a7929042754082407240324087a9b097b487b38742a5a09450a2a792904287a9a2869286a094)) = box8291_15_gram33_run32 := by decide +kernel

private def box8291_15_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram33_run32.bind (run row8291Orientation.signs 32 0x87a9b387a286a0945074b243b043b052b3429042b4807540824042a55074b243b04354a250a2a792b052b342b480754087a9b387a2869286a0945074b243b04354a250a2a792b052b3429042b480754082407240324087a9b38742a5a0945074b243b04354a250a2a7928062b052))).map Grid.toRows)
private def box8291_15_gram33_run64 : Option (Grid 12) := box8291_15_gram33_run64Rows.map Grid.ofRows
private theorem box8291_15_gram33_run64_eq : (box8291_15_gram33_run32.bind (run row8291Orientation.signs 32 0x87a9b387a286a0945074b243b043b052b3429042b4807540824042a55074b243b04354a250a2a792b052b342b480754087a9b387a2869286a0945074b243b04354a250a2a792b052b3429042b480754082407240324087a9b38742a5a0945074b243b04354a250a2a7928062b052)) = box8291_15_gram33_run64 := by decide +kernel

private def box8291_15_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram33_run64.bind (run row8291Orientation.signs 23 0x87a9b387a286a0945074b243b043b052b3429042b4807540824042a55074b243b04354a250a2a792b052b342b480))).map Grid.toRows)
private def box8291_15_gram33_run96 : Option (Grid 12) := box8291_15_gram33_run96Rows.map Grid.ofRows
private theorem box8291_15_gram33_run96_eq : (box8291_15_gram33_run64.bind (run row8291Orientation.signs 23 0x87a9b387a286a0945074b243b043b052b3429042b4807540824042a55074b243b04354a250a2a792b052b342b480)) = box8291_15_gram33_run96 := by decide +kernel

private theorem box8291_15_gram33_run : box8291_15_gram27_right.bind (run row8291Orientation.signs 119 0x87a9b387a286a0945074b243b043b052b3429042b4807540824042a55074b243b04354a250a2a792b052b342b480754087a9b387a2869286a0945074b243b04354a250a2a792b052b3429042b480754082407240324087a9b38742a5a0945074b243b04354a250a2a7928062b052b3429042754087a9b487b387a2869286a0945074b24354a250a2a7929042754082407240324087a9b097b487b38742a5a09450a2a792904287a9a2869286a0945074a79280629042754053408240724042a5507454a250a28062a2869286a09482408062824083a68062a340723080a68296b374a06470439261634021404310) = box8291_15_gram33_run96 :=
  run_from_eq row8291Orientation.signs 32 87 0x87a9b387a286a0945074b243b043b052b3429042b4807540824042a55074b243b04354a250a2a792b052b342b480754087a9b387a2869286a0945074b243b04354a250a2a792b052b3429042b480754082407240324087a9b38742a5a0945074b243b04354a250a2a7928062b052b3429042754087a9b487b387a2869286a0945074b24354a250a2a7929042754082407240324087a9b097b487b38742a5a09450a2a792904287a9a2869286a0945074a79280629042754053408240724042a5507454a250a28062a2869286a09482408062824083a68062a340723080a68296b374a06470439261634021404310 box8291_15_gram33_run0_eq (run_from_eq row8291Orientation.signs 32 55 0x87a9b387a286a0945074b243b043b052b3429042b4807540824042a55074b243b04354a250a2a792b052b342b480754087a9b387a2869286a0945074b243b04354a250a2a792b052b3429042b480754082407240324087a9b38742a5a0945074b243b04354a250a2a7928062b052b3429042754087a9b487b387a2869286a0945074b24354a250a2a7929042754082407240324087a9b097b487b38742a5a09450a2a792904287a9a2869286a094 box8291_15_gram33_run32_eq (run_from_eq row8291Orientation.signs 32 23 0x87a9b387a286a0945074b243b043b052b3429042b4807540824042a55074b243b04354a250a2a792b052b342b480754087a9b387a2869286a0945074b243b04354a250a2a792b052b3429042b480754082407240324087a9b38742a5a0945074b243b04354a250a2a7928062b052 box8291_15_gram33_run64_eq (box8291_15_gram33_run96_eq)))

private def box8291_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram33_run96 0 0 0 6 (147394555198935) false).map Grid.toRows)
private def box8291_15_gram33_left : Option (Grid 12) := box8291_15_gram33_leftRows.map Grid.ofRows
private theorem box8291_15_gram33_left_eq : splitChild? row8291Orientation.signs box8291_15_gram33_run96 0 0 0 6 (147394555198935) false = box8291_15_gram33_left := by decide +kernel

private def box8291_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram33_run96 0 0 0 6 (147394555198935) true).map Grid.toRows)
private def box8291_15_gram33_right : Option (Grid 12) := box8291_15_gram33_rightRows.map Grid.ofRows
private theorem box8291_15_gram33_right_eq : splitChild? row8291Orientation.signs box8291_15_gram33_run96 0 0 0 6 (147394555198935) true = box8291_15_gram33_right := by decide +kernel

private def box8291_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram33_left.bind (run row8291Orientation.signs 32 0xb2a5b243ba80b480b374b074b042b480b074b042b480b074b243b052b342b4803240b38783a642a55074b243b04354a250a28062b052b342b480754063403240))).map Grid.toRows)
private def box8291_15_gram34_run0 : Option (Grid 12) := box8291_15_gram34_run0Rows.map Grid.ofRows
private theorem box8291_15_gram34_run0_eq : (box8291_15_gram33_left.bind (run row8291Orientation.signs 32 0xb2a5b243ba80b480b374b074b042b480b074b042b480b074b243b052b342b4803240b38783a642a55074b243b04354a250a28062b052b342b480754063403240)) = box8291_15_gram34_run0 := by decide +kernel

private theorem box8291_15_gram34_run : box8291_15_gram33_left.bind (run row8291Orientation.signs 32 0xb2a5b243ba80b480b374b074b042b480b074b042b480b074b243b052b342b4803240b38783a642a55074b243b04354a250a28062b052b342b480754063403240) = box8291_15_gram34_run0 :=
  box8291_15_gram34_run0_eq

def box8291_15_gram34 : Tree 12 := .close 32 0xb2a5b243ba80b480b374b074b042b480b074b042b480b074b243b052b342b4803240b38783a642a55074b243b04354a250a28062b052b342b480754063403240
private theorem box8291_15_gram34_checked : box8291_15_gram34.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box8291_15_gram34_run (by decide +kernel)

private def box8291_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram33_right.bind (run row8291Orientation.signs 25 0x754075b850b854a885b7b08785a6b04350a2653285a07540652053b7b38783a680a6a086a0645062b342b480834063406310))).map Grid.toRows)
private def box8291_15_gram35_run0 : Option (Grid 12) := box8291_15_gram35_run0Rows.map Grid.ofRows
private theorem box8291_15_gram35_run0_eq : (box8291_15_gram33_right.bind (run row8291Orientation.signs 25 0x754075b850b854a885b7b08785a6b04350a2653285a07540652053b7b38783a680a6a086a0645062b342b480834063406310)) = box8291_15_gram35_run0 := by decide +kernel

private theorem box8291_15_gram35_run : box8291_15_gram33_right.bind (run row8291Orientation.signs 25 0x754075b850b854a885b7b08785a6b04350a2653285a07540652053b7b38783a680a6a086a0645062b342b480834063406310) = box8291_15_gram35_run0 :=
  box8291_15_gram35_run0_eq

def box8291_15_gram35 : Tree 12 := .close 25 0x754075b850b854a885b7b08785a6b04350a2653285a07540652053b7b38783a680a6a086a0645062b342b480834063406310
private theorem box8291_15_gram35_checked : box8291_15_gram35.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box8291_15_gram35_run (by decide +kernel)

def box8291_15_gram33 : Tree 12 := .split 119 0x87a9b387a286a0945074b243b043b052b3429042b4807540824042a55074b243b04354a250a2a792b052b342b480754087a9b387a2869286a0945074b243b04354a250a2a792b052b3429042b480754082407240324087a9b38742a5a0945074b243b04354a250a2a7928062b052b3429042754087a9b487b387a2869286a0945074b24354a250a2a7929042754082407240324087a9b097b487b38742a5a09450a2a792904287a9a2869286a0945074a79280629042754053408240724042a5507454a250a28062a2869286a09482408062824083a68062a340723080a68296b374a06470439261634021404310 0 6 (147394555198935) box8291_15_gram34 box8291_15_gram35
private theorem box8291_15_gram33_checked : box8291_15_gram33.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box8291_15_gram33_run box8291_15_gram33_left_eq box8291_15_gram33_right_eq box8291_15_gram34_checked box8291_15_gram35_checked

def box8291_15_gram27 : Tree 12 := .split 6 0x829692609084532080a6a064 0 4 (42046337152516) box8291_15_gram28 box8291_15_gram33
private theorem box8291_15_gram27_checked : box8291_15_gram27.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box8291_15_gram27_run box8291_15_gram27_left_eq box8291_15_gram27_right_eq box8291_15_gram28_checked box8291_15_gram33_checked

def box8291_15_gram23 : Tree 12 := .split 5 0x70317143904132404310 0 6 (136711083994814) box8291_15_gram24 box8291_15_gram27
theorem box8291_15_gram23_checked : box8291_15_gram23.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box8291_15_gram23_run box8291_15_gram23_left_eq box8291_15_gram23_right_eq box8291_15_gram24_checked box8291_15_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
