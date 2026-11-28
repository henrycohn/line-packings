module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box02.Bounds

/-! # Gram checks for row 27679 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_2_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram69_left.bind (run row27679Orientation.signs 1 0xb184))).map Grid.toRows)
private def box27679_2_gram70_run0 : Option (Grid 12) := box27679_2_gram70_run0Rows.map Grid.ofRows
private theorem box27679_2_gram70_run0_eq : (box27679_2_gram69_left.bind (run row27679Orientation.signs 1 0xb184)) = box27679_2_gram70_run0 := by decide +kernel

private theorem box27679_2_gram70_run : box27679_2_gram69_left.bind (run row27679Orientation.signs 1 0xb184) = box27679_2_gram70_run0 :=
  box27679_2_gram70_run0_eq

private def box27679_2_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram70_run0 0 0 1 7 (-80113272209722) false).map Grid.toRows)
private def box27679_2_gram70_left : Option (Grid 12) := box27679_2_gram70_leftRows.map Grid.ofRows
private theorem box27679_2_gram70_left_eq : splitChild? row27679Orientation.signs box27679_2_gram70_run0 0 0 1 7 (-80113272209722) false = box27679_2_gram70_left := by decide +kernel

private def box27679_2_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram70_run0 0 0 1 7 (-80113272209722) true).map Grid.toRows)
private def box27679_2_gram70_right : Option (Grid 12) := box27679_2_gram70_rightRows.map Grid.ofRows
private theorem box27679_2_gram70_right_eq : splitChild? row27679Orientation.signs box27679_2_gram70_run0 0 0 1 7 (-80113272209722) true = box27679_2_gram70_right := by decide +kernel

private theorem box27679_2_gram71_run : box27679_2_gram70_left.bind (run row27679Orientation.signs 0 0x0) = box27679_2_gram70_left :=
  run_from_zero row27679Orientation.signs 0 box27679_2_gram70_left

private def box27679_2_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram70_left 0 0 3 4 (143904922822373) false).map Grid.toRows)
private def box27679_2_gram71_left : Option (Grid 12) := box27679_2_gram71_leftRows.map Grid.ofRows
private theorem box27679_2_gram71_left_eq : splitChild? row27679Orientation.signs box27679_2_gram70_left 0 0 3 4 (143904922822373) false = box27679_2_gram71_left := by decide +kernel

private def box27679_2_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram70_left 0 0 3 4 (143904922822373) true).map Grid.toRows)
private def box27679_2_gram71_right : Option (Grid 12) := box27679_2_gram71_rightRows.map Grid.ofRows
private theorem box27679_2_gram71_right_eq : splitChild? row27679Orientation.signs box27679_2_gram70_left 0 0 3 4 (143904922822373) true = box27679_2_gram71_right := by decide +kernel

private def box27679_2_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram71_left.bind (run row27679Orientation.signs 4 0xb083804354314031))).map Grid.toRows)
private def box27679_2_gram72_run0 : Option (Grid 12) := box27679_2_gram72_run0Rows.map Grid.ofRows
private theorem box27679_2_gram72_run0_eq : (box27679_2_gram71_left.bind (run row27679Orientation.signs 4 0xb083804354314031)) = box27679_2_gram72_run0 := by decide +kernel

private theorem box27679_2_gram72_run : box27679_2_gram71_left.bind (run row27679Orientation.signs 4 0xb083804354314031) = box27679_2_gram72_run0 :=
  box27679_2_gram72_run0_eq

private def box27679_2_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram72_run0 0 0 1 7 (-90839895924028) false).map Grid.toRows)
private def box27679_2_gram72_left : Option (Grid 12) := box27679_2_gram72_leftRows.map Grid.ofRows
private theorem box27679_2_gram72_left_eq : splitChild? row27679Orientation.signs box27679_2_gram72_run0 0 0 1 7 (-90839895924028) false = box27679_2_gram72_left := by decide +kernel

private def box27679_2_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram72_run0 0 0 1 7 (-90839895924028) true).map Grid.toRows)
private def box27679_2_gram72_right : Option (Grid 12) := box27679_2_gram72_rightRows.map Grid.ofRows
private theorem box27679_2_gram72_right_eq : splitChild? row27679Orientation.signs box27679_2_gram72_run0 0 0 1 7 (-90839895924028) true = box27679_2_gram72_right := by decide +kernel

private def box27679_2_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram72_left.bind (run row27679Orientation.signs 11 0xa8979740703198408073547182719741754173417041))).map Grid.toRows)
private def box27679_2_gram73_run0 : Option (Grid 12) := box27679_2_gram73_run0Rows.map Grid.ofRows
private theorem box27679_2_gram73_run0_eq : (box27679_2_gram72_left.bind (run row27679Orientation.signs 11 0xa8979740703198408073547182719741754173417041)) = box27679_2_gram73_run0 := by decide +kernel

private theorem box27679_2_gram73_run : box27679_2_gram72_left.bind (run row27679Orientation.signs 11 0xa8979740703198408073547182719741754173417041) = box27679_2_gram73_run0 :=
  box27679_2_gram73_run0_eq

private def box27679_2_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram73_run0 0 0 3 4 (133739711482883) false).map Grid.toRows)
private def box27679_2_gram73_left : Option (Grid 12) := box27679_2_gram73_leftRows.map Grid.ofRows
private theorem box27679_2_gram73_left_eq : splitChild? row27679Orientation.signs box27679_2_gram73_run0 0 0 3 4 (133739711482883) false = box27679_2_gram73_left := by decide +kernel

private def box27679_2_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram73_run0 0 0 3 4 (133739711482883) true).map Grid.toRows)
private def box27679_2_gram73_right : Option (Grid 12) := box27679_2_gram73_rightRows.map Grid.ofRows
private theorem box27679_2_gram73_right_eq : splitChild? row27679Orientation.signs box27679_2_gram73_run0 0 0 3 4 (133739711482883) true = box27679_2_gram73_right := by decide +kernel

private def box27679_2_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram73_left.bind (run row27679Orientation.signs 32 0x81b991b8b1a5a175a17475a38193a4539843b5435481847185ba75baa897a397a387b584b384819398438543b781847154719741a82121308510321085a7a897b184b19381939873827321738073756398439143327175417341504154314031))).map Grid.toRows)
private def box27679_2_gram74_run0 : Option (Grid 12) := box27679_2_gram74_run0Rows.map Grid.ofRows
private theorem box27679_2_gram74_run0_eq : (box27679_2_gram73_left.bind (run row27679Orientation.signs 32 0x81b991b8b1a5a175a17475a38193a4539843b5435481847185ba75baa897a397a387b584b384819398438543b781847154719741a82121308510321085a7a897b184b19381939873827321738073756398439143327175417341504154314031)) = box27679_2_gram74_run0 := by decide +kernel

private def box27679_2_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram74_run0.bind (run row27679Orientation.signs 16 0x81b991b8b1a5a175a17475a38193a4539843b5435481847185ba75baa897a397))).map Grid.toRows)
private def box27679_2_gram74_run32 : Option (Grid 12) := box27679_2_gram74_run32Rows.map Grid.ofRows
private theorem box27679_2_gram74_run32_eq : (box27679_2_gram74_run0.bind (run row27679Orientation.signs 16 0x81b991b8b1a5a175a17475a38193a4539843b5435481847185ba75baa897a397)) = box27679_2_gram74_run32 := by decide +kernel

private theorem box27679_2_gram74_run : box27679_2_gram73_left.bind (run row27679Orientation.signs 48 0x81b991b8b1a5a175a17475a38193a4539843b5435481847185ba75baa897a397a387b584b384819398438543b781847154719741a82121308510321085a7a897b184b19381939873827321738073756398439143327175417341504154314031) = box27679_2_gram74_run32 :=
  run_from_eq row27679Orientation.signs 32 16 0x81b991b8b1a5a175a17475a38193a4539843b5435481847185ba75baa897a397a387b584b384819398438543b781847154719741a82121308510321085a7a897b184b19381939873827321738073756398439143327175417341504154314031 box27679_2_gram74_run0_eq (box27679_2_gram74_run32_eq)

def box27679_2_gram74 : Tree 12 := .close 48 0x81b991b8b1a5a175a17475a38193a4539843b5435481847185ba75baa897a397a387b584b384819398438543b781847154719741a82121308510321085a7a897b184b19381939873827321738073756398439143327175417341504154314031
private theorem box27679_2_gram74_checked : box27679_2_gram74.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram73_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram74_run (by decide +kernel)

private def box27679_2_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram73_right.bind (run row27679Orientation.signs 32 0x53a7a38773a5a375a35475a3a453a4715471a3715371a341a387a187a17575a375a1a471a821a387a187a132a821a39781939873827321739741327098409740a387984391439043734170414031))).map Grid.toRows)
private def box27679_2_gram75_run0 : Option (Grid 12) := box27679_2_gram75_run0Rows.map Grid.ofRows
private theorem box27679_2_gram75_run0_eq : (box27679_2_gram73_right.bind (run row27679Orientation.signs 32 0x53a7a38773a5a375a35475a3a453a4715471a3715371a341a387a187a17575a375a1a471a821a387a187a132a821a39781939873827321739741327098409740a387984391439043734170414031)) = box27679_2_gram75_run0 := by decide +kernel

private def box27679_2_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram75_run0.bind (run row27679Orientation.signs 7 0x53a7a38773a5a375a35475a3a453))).map Grid.toRows)
private def box27679_2_gram75_run32 : Option (Grid 12) := box27679_2_gram75_run32Rows.map Grid.ofRows
private theorem box27679_2_gram75_run32_eq : (box27679_2_gram75_run0.bind (run row27679Orientation.signs 7 0x53a7a38773a5a375a35475a3a453)) = box27679_2_gram75_run32 := by decide +kernel

private theorem box27679_2_gram75_run : box27679_2_gram73_right.bind (run row27679Orientation.signs 39 0x53a7a38773a5a375a35475a3a453a4715471a3715371a341a387a187a17575a375a1a471a821a387a187a132a821a39781939873827321739741327098409740a387984391439043734170414031) = box27679_2_gram75_run32 :=
  run_from_eq row27679Orientation.signs 32 7 0x53a7a38773a5a375a35475a3a453a4715471a3715371a341a387a187a17575a375a1a471a821a387a187a132a821a39781939873827321739741327098409740a387984391439043734170414031 box27679_2_gram75_run0_eq (box27679_2_gram75_run32_eq)

def box27679_2_gram75 : Tree 12 := .close 39 0x53a7a38773a5a375a35475a3a453a4715471a3715371a341a387a187a17575a375a1a471a821a387a187a132a821a39781939873827321739741327098409740a387984391439043734170414031
private theorem box27679_2_gram75_checked : box27679_2_gram75.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram73_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram75_run (by decide +kernel)

def box27679_2_gram73 : Tree 12 := .split 11 0xa8979740703198408073547182719741754173417041 3 4 (133739711482883) box27679_2_gram74 box27679_2_gram75
private theorem box27679_2_gram73_checked : box27679_2_gram73.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram72_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram73_run box27679_2_gram73_left_eq box27679_2_gram73_right_eq box27679_2_gram74_checked box27679_2_gram75_checked

private def box27679_2_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram72_right.bind (run row27679Orientation.signs 5 0x70319840807373417041))).map Grid.toRows)
private def box27679_2_gram76_run0 : Option (Grid 12) := box27679_2_gram76_run0Rows.map Grid.ofRows
private theorem box27679_2_gram76_run0_eq : (box27679_2_gram72_right.bind (run row27679Orientation.signs 5 0x70319840807373417041)) = box27679_2_gram76_run0 := by decide +kernel

private theorem box27679_2_gram76_run : box27679_2_gram72_right.bind (run row27679Orientation.signs 5 0x70319840807373417041) = box27679_2_gram76_run0 :=
  box27679_2_gram76_run0_eq

private def box27679_2_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram76_run0 0 0 3 4 (133739711482883) false).map Grid.toRows)
private def box27679_2_gram76_left : Option (Grid 12) := box27679_2_gram76_leftRows.map Grid.ofRows
private theorem box27679_2_gram76_left_eq : splitChild? row27679Orientation.signs box27679_2_gram76_run0 0 0 3 4 (133739711482883) false = box27679_2_gram76_left := by decide +kernel

private def box27679_2_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram76_run0 0 0 3 4 (133739711482883) true).map Grid.toRows)
private def box27679_2_gram76_right : Option (Grid 12) := box27679_2_gram76_rightRows.map Grid.ofRows
private theorem box27679_2_gram76_right_eq : splitChild? row27679Orientation.signs box27679_2_gram76_run0 0 0 3 4 (133739711482883) true = box27679_2_gram76_right := by decide +kernel

private def box27679_2_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram76_left.bind (run row27679Orientation.signs 32 0x843184a781a7a475a17581939853a45375815481a8719571857185ba75baa8b7a387a18781939843b543b7815481847185baa8b7a397b384b18481939843b543b78184715471b7409740b340b084b1938193807398439143904375417341704154314031))).map Grid.toRows)
private def box27679_2_gram77_run0 : Option (Grid 12) := box27679_2_gram77_run0Rows.map Grid.ofRows
private theorem box27679_2_gram77_run0_eq : (box27679_2_gram76_left.bind (run row27679Orientation.signs 32 0x843184a781a7a475a17581939853a45375815481a8719571857185ba75baa8b7a387a18781939843b543b7815481847185baa8b7a397b384b18481939843b543b78184715471b7409740b340b084b1938193807398439143904375417341704154314031)) = box27679_2_gram77_run0 := by decide +kernel

private def box27679_2_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram77_run0.bind (run row27679Orientation.signs 18 0x843184a781a7a475a17581939853a45375815481a8719571857185ba75baa8b7a387a187))).map Grid.toRows)
private def box27679_2_gram77_run32 : Option (Grid 12) := box27679_2_gram77_run32Rows.map Grid.ofRows
private theorem box27679_2_gram77_run32_eq : (box27679_2_gram77_run0.bind (run row27679Orientation.signs 18 0x843184a781a7a475a17581939853a45375815481a8719571857185ba75baa8b7a387a187)) = box27679_2_gram77_run32 := by decide +kernel

private theorem box27679_2_gram77_run : box27679_2_gram76_left.bind (run row27679Orientation.signs 50 0x843184a781a7a475a17581939853a45375815481a8719571857185ba75baa8b7a387a18781939843b543b7815481847185baa8b7a397b384b18481939843b543b78184715471b7409740b340b084b1938193807398439143904375417341704154314031) = box27679_2_gram77_run32 :=
  run_from_eq row27679Orientation.signs 32 18 0x843184a781a7a475a17581939853a45375815481a8719571857185ba75baa8b7a387a18781939843b543b7815481847185baa8b7a397b384b18481939843b543b78184715471b7409740b340b084b1938193807398439143904375417341704154314031 box27679_2_gram77_run0_eq (box27679_2_gram77_run32_eq)

def box27679_2_gram77 : Tree 12 := .close 50 0x843184a781a7a475a17581939853a45375815481a8719571857185ba75baa8b7a387a18781939843b543b7815481847185baa8b7a397b384b18481939843b543b78184715471b7409740b340b084b1938193807398439143904375417341704154314031
private theorem box27679_2_gram77_checked : box27679_2_gram77.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram76_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram77_run (by decide +kernel)

private def box27679_2_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram76_right.bind (run row27679Orientation.signs 32 0x21b882a7b296a296b1a52185a1759265b58452a3758385738273a65395718261a3415341a490a94085baa1875296a376a175617575a3a653a453a871b571957185715471a0515097a387a187a08775a3a8637563a653a38786b9a8b7b6838673b7818671b290927086b98697a3976197b184b08481939873b6737632b7819571847197412180827032709840b193b78381732173807376539843914390438043734170414031))).map Grid.toRows)
private def box27679_2_gram78_run0 : Option (Grid 12) := box27679_2_gram78_run0Rows.map Grid.ofRows
private theorem box27679_2_gram78_run0_eq : (box27679_2_gram76_right.bind (run row27679Orientation.signs 32 0x21b882a7b296a296b1a52185a1759265b58452a3758385738273a65395718261a3415341a490a94085baa1875296a376a175617575a3a653a453a871b571957185715471a0515097a387a187a08775a3a8637563a653a38786b9a8b7b6838673b7818671b290927086b98697a3976197b184b08481939873b6737632b7819571847197412180827032709840b193b78381732173807376539843914390438043734170414031)) = box27679_2_gram78_run0 := by decide +kernel

private def box27679_2_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram78_run0.bind (run row27679Orientation.signs 32 0x21b882a7b296a296b1a52185a1759265b58452a3758385738273a65395718261a3415341a490a94085baa1875296a376a175617575a3a653a453a871b571957185715471a0515097a387a187a08775a3a8637563a653a38786b9a8b7b6838673b7818671b290))).map Grid.toRows)
private def box27679_2_gram78_run32 : Option (Grid 12) := box27679_2_gram78_run32Rows.map Grid.ofRows
private theorem box27679_2_gram78_run32_eq : (box27679_2_gram78_run0.bind (run row27679Orientation.signs 32 0x21b882a7b296a296b1a52185a1759265b58452a3758385738273a65395718261a3415341a490a94085baa1875296a376a175617575a3a653a453a871b571957185715471a0515097a387a187a08775a3a8637563a653a38786b9a8b7b6838673b7818671b290)) = box27679_2_gram78_run32 := by decide +kernel

private def box27679_2_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram78_run32.bind (run row27679Orientation.signs 19 0x21b882a7b296a296b1a52185a1759265b58452a3758385738273a65395718261a3415341a490))).map Grid.toRows)
private def box27679_2_gram78_run64 : Option (Grid 12) := box27679_2_gram78_run64Rows.map Grid.ofRows
private theorem box27679_2_gram78_run64_eq : (box27679_2_gram78_run32.bind (run row27679Orientation.signs 19 0x21b882a7b296a296b1a52185a1759265b58452a3758385738273a65395718261a3415341a490)) = box27679_2_gram78_run64 := by decide +kernel

private theorem box27679_2_gram78_run : box27679_2_gram76_right.bind (run row27679Orientation.signs 83 0x21b882a7b296a296b1a52185a1759265b58452a3758385738273a65395718261a3415341a490a94085baa1875296a376a175617575a3a653a453a871b571957185715471a0515097a387a187a08775a3a8637563a653a38786b9a8b7b6838673b7818671b290927086b98697a3976197b184b08481939873b6737632b7819571847197412180827032709840b193b78381732173807376539843914390438043734170414031) = box27679_2_gram78_run64 :=
  run_from_eq row27679Orientation.signs 32 51 0x21b882a7b296a296b1a52185a1759265b58452a3758385738273a65395718261a3415341a490a94085baa1875296a376a175617575a3a653a453a871b571957185715471a0515097a387a187a08775a3a8637563a653a38786b9a8b7b6838673b7818671b290927086b98697a3976197b184b08481939873b6737632b7819571847197412180827032709840b193b78381732173807376539843914390438043734170414031 box27679_2_gram78_run0_eq (run_from_eq row27679Orientation.signs 32 19 0x21b882a7b296a296b1a52185a1759265b58452a3758385738273a65395718261a3415341a490a94085baa1875296a376a175617575a3a653a453a871b571957185715471a0515097a387a187a08775a3a8637563a653a38786b9a8b7b6838673b7818671b290 box27679_2_gram78_run32_eq (box27679_2_gram78_run64_eq))

def box27679_2_gram78 : Tree 12 := .close 83 0x21b882a7b296a296b1a52185a1759265b58452a3758385738273a65395718261a3415341a490a94085baa1875296a376a175617575a3a653a453a871b571957185715471a0515097a387a187a08775a3a8637563a653a38786b9a8b7b6838673b7818671b290927086b98697a3976197b184b08481939873b6737632b7819571847197412180827032709840b193b78381732173807376539843914390438043734170414031
private theorem box27679_2_gram78_checked : box27679_2_gram78.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram76_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram78_run (by decide +kernel)

def box27679_2_gram76 : Tree 12 := .split 5 0x70319840807373417041 3 4 (133739711482883) box27679_2_gram77 box27679_2_gram78
private theorem box27679_2_gram76_checked : box27679_2_gram76.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram72_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram76_run box27679_2_gram76_left_eq box27679_2_gram76_right_eq box27679_2_gram77_checked box27679_2_gram78_checked

def box27679_2_gram72 : Tree 12 := .split 4 0xb083804354314031 1 7 (-90839895924028) box27679_2_gram73 box27679_2_gram76
private theorem box27679_2_gram72_checked : box27679_2_gram72.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram71_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram72_run box27679_2_gram72_left_eq box27679_2_gram72_right_eq box27679_2_gram73_checked box27679_2_gram76_checked

private def box27679_2_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram71_right.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_2_gram79_run0 : Option (Grid 12) := box27679_2_gram79_run0Rows.map Grid.ofRows
private theorem box27679_2_gram79_run0_eq : (box27679_2_gram71_right.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_2_gram79_run0 := by decide +kernel

private theorem box27679_2_gram79_run : box27679_2_gram71_right.bind (run row27679Orientation.signs 2 0x70317341) = box27679_2_gram79_run0 :=
  box27679_2_gram79_run0_eq

private def box27679_2_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram79_run0 0 0 1 7 (-90839895924028) false).map Grid.toRows)
private def box27679_2_gram79_left : Option (Grid 12) := box27679_2_gram79_leftRows.map Grid.ofRows
private theorem box27679_2_gram79_left_eq : splitChild? row27679Orientation.signs box27679_2_gram79_run0 0 0 1 7 (-90839895924028) false = box27679_2_gram79_left := by decide +kernel

private def box27679_2_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram79_run0 0 0 1 7 (-90839895924028) true).map Grid.toRows)
private def box27679_2_gram79_right : Option (Grid 12) := box27679_2_gram79_rightRows.map Grid.ofRows
private theorem box27679_2_gram79_right_eq : splitChild? row27679Orientation.signs box27679_2_gram79_run0 0 0 1 7 (-90839895924028) true = box27679_2_gram79_right := by decide +kernel

private def box27679_2_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram79_left.bind (run row27679Orientation.signs 2 0x76538271))).map Grid.toRows)
private def box27679_2_gram80_run0 : Option (Grid 12) := box27679_2_gram80_run0Rows.map Grid.ofRows
private theorem box27679_2_gram80_run0_eq : (box27679_2_gram79_left.bind (run row27679Orientation.signs 2 0x76538271)) = box27679_2_gram80_run0 := by decide +kernel

private theorem box27679_2_gram80_run : box27679_2_gram79_left.bind (run row27679Orientation.signs 2 0x76538271) = box27679_2_gram80_run0 :=
  box27679_2_gram80_run0_eq

private def box27679_2_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram80_run0 0 0 3 4 (154070134161863) false).map Grid.toRows)
private def box27679_2_gram80_left : Option (Grid 12) := box27679_2_gram80_leftRows.map Grid.ofRows
private theorem box27679_2_gram80_left_eq : splitChild? row27679Orientation.signs box27679_2_gram80_run0 0 0 3 4 (154070134161863) false = box27679_2_gram80_left := by decide +kernel

private def box27679_2_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram80_run0 0 0 3 4 (154070134161863) true).map Grid.toRows)
private def box27679_2_gram80_right : Option (Grid 12) := box27679_2_gram80_rightRows.map Grid.ofRows
private theorem box27679_2_gram80_right_eq : splitChild? row27679Orientation.signs box27679_2_gram80_run0 0 0 3 4 (154070134161863) true = box27679_2_gram80_right := by decide +kernel

private def box27679_2_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram80_left.bind (run row27679Orientation.signs 32 0xa17676a5a175617575a3a673a653a371a321a387a187a17575a3a132a821a38781939873a8219840a3976197827321737563763284719741327097408173807391439043734170414031))).map Grid.toRows)
private def box27679_2_gram81_run0 : Option (Grid 12) := box27679_2_gram81_run0Rows.map Grid.ofRows
private theorem box27679_2_gram81_run0_eq : (box27679_2_gram80_left.bind (run row27679Orientation.signs 32 0xa17676a5a175617575a3a673a653a371a321a387a187a17575a3a132a821a38781939873a8219840a3976197827321737563763284719741327097408173807391439043734170414031)) = box27679_2_gram81_run0 := by decide +kernel

private def box27679_2_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram81_run0.bind (run row27679Orientation.signs 5 0xa17676a5a175617575a3))).map Grid.toRows)
private def box27679_2_gram81_run32 : Option (Grid 12) := box27679_2_gram81_run32Rows.map Grid.ofRows
private theorem box27679_2_gram81_run32_eq : (box27679_2_gram81_run0.bind (run row27679Orientation.signs 5 0xa17676a5a175617575a3)) = box27679_2_gram81_run32 := by decide +kernel

private theorem box27679_2_gram81_run : box27679_2_gram80_left.bind (run row27679Orientation.signs 37 0xa17676a5a175617575a3a673a653a371a321a387a187a17575a3a132a821a38781939873a8219840a3976197827321737563763284719741327097408173807391439043734170414031) = box27679_2_gram81_run32 :=
  run_from_eq row27679Orientation.signs 32 5 0xa17676a5a175617575a3a673a653a371a321a387a187a17575a3a132a821a38781939873a8219840a3976197827321737563763284719741327097408173807391439043734170414031 box27679_2_gram81_run0_eq (box27679_2_gram81_run32_eq)

def box27679_2_gram81 : Tree 12 := .close 37 0xa17676a5a175617575a3a673a653a371a321a387a187a17575a3a132a821a38781939873a8219840a3976197827321737563763284719741327097408173807391439043734170414031
private theorem box27679_2_gram81_checked : box27679_2_gram81.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram80_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram81_run (by decide +kernel)

private def box27679_2_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram80_right.bind (run row27679Orientation.signs 19 0xa132a821a165a673a3976197a387827321737632974132709740914091439043734170414031))).map Grid.toRows)
private def box27679_2_gram82_run0 : Option (Grid 12) := box27679_2_gram82_run0Rows.map Grid.ofRows
private theorem box27679_2_gram82_run0_eq : (box27679_2_gram80_right.bind (run row27679Orientation.signs 19 0xa132a821a165a673a3976197a387827321737632974132709740914091439043734170414031)) = box27679_2_gram82_run0 := by decide +kernel

private theorem box27679_2_gram82_run : box27679_2_gram80_right.bind (run row27679Orientation.signs 19 0xa132a821a165a673a3976197a387827321737632974132709740914091439043734170414031) = box27679_2_gram82_run0 :=
  box27679_2_gram82_run0_eq

private def box27679_2_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram82_run0 0 0 1 7 (-96203207781181) false).map Grid.toRows)
private def box27679_2_gram82_left : Option (Grid 12) := box27679_2_gram82_leftRows.map Grid.ofRows
private theorem box27679_2_gram82_left_eq : splitChild? row27679Orientation.signs box27679_2_gram82_run0 0 0 1 7 (-96203207781181) false = box27679_2_gram82_left := by decide +kernel

private def box27679_2_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram82_run0 0 0 1 7 (-96203207781181) true).map Grid.toRows)
private def box27679_2_gram82_right : Option (Grid 12) := box27679_2_gram82_rightRows.map Grid.ofRows
private theorem box27679_2_gram82_right_eq : splitChild? row27679Orientation.signs box27679_2_gram82_run0 0 0 1 7 (-96203207781181) true = box27679_2_gram82_right := by decide +kernel

private def box27679_2_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram82_left.bind (run row27679Orientation.signs 16 0xa187a17575a375637632a821a3213270a387a165a67382738173217373417041))).map Grid.toRows)
private def box27679_2_gram83_run0 : Option (Grid 12) := box27679_2_gram83_run0Rows.map Grid.ofRows
private theorem box27679_2_gram83_run0_eq : (box27679_2_gram82_left.bind (run row27679Orientation.signs 16 0xa187a17575a375637632a821a3213270a387a165a67382738173217373417041)) = box27679_2_gram83_run0 := by decide +kernel

private theorem box27679_2_gram83_run : box27679_2_gram82_left.bind (run row27679Orientation.signs 16 0xa187a17575a375637632a821a3213270a387a165a67382738173217373417041) = box27679_2_gram83_run0 :=
  box27679_2_gram83_run0_eq

def box27679_2_gram83 : Tree 12 := .close 16 0xa187a17575a375637632a821a3213270a387a165a67382738173217373417041
private theorem box27679_2_gram83_checked : box27679_2_gram83.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram82_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram83_run (by decide +kernel)

private def box27679_2_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram82_right.bind (run row27679Orientation.signs 11 0x73a5a365a673756376323270a397a387974173417041))).map Grid.toRows)
private def box27679_2_gram84_run0 : Option (Grid 12) := box27679_2_gram84_run0Rows.map Grid.ofRows
private theorem box27679_2_gram84_run0_eq : (box27679_2_gram82_right.bind (run row27679Orientation.signs 11 0x73a5a365a673756376323270a397a387974173417041)) = box27679_2_gram84_run0 := by decide +kernel

private theorem box27679_2_gram84_run : box27679_2_gram82_right.bind (run row27679Orientation.signs 11 0x73a5a365a673756376323270a397a387974173417041) = box27679_2_gram84_run0 :=
  box27679_2_gram84_run0_eq

def box27679_2_gram84 : Tree 12 := .close 11 0x73a5a365a673756376323270a397a387974173417041
private theorem box27679_2_gram84_checked : box27679_2_gram84.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram82_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram84_run (by decide +kernel)

def box27679_2_gram82 : Tree 12 := .split 19 0xa132a821a165a673a3976197a387827321737632974132709740914091439043734170414031 1 7 (-96203207781181) box27679_2_gram83 box27679_2_gram84
private theorem box27679_2_gram82_checked : box27679_2_gram82.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram80_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram82_run box27679_2_gram82_left_eq box27679_2_gram82_right_eq box27679_2_gram83_checked box27679_2_gram84_checked

def box27679_2_gram80 : Tree 12 := .split 2 0x76538271 3 4 (154070134161863) box27679_2_gram81 box27679_2_gram82
private theorem box27679_2_gram80_checked : box27679_2_gram80.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram79_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram80_run box27679_2_gram80_left_eq box27679_2_gram80_right_eq box27679_2_gram81_checked box27679_2_gram82_checked

private theorem box27679_2_gram85_run : box27679_2_gram79_right.bind (run row27679Orientation.signs 0 0x0) = box27679_2_gram79_right :=
  run_from_zero row27679Orientation.signs 0 box27679_2_gram79_right

private def box27679_2_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram79_right 0 0 3 4 (154070134161863) false).map Grid.toRows)
private def box27679_2_gram85_left : Option (Grid 12) := box27679_2_gram85_leftRows.map Grid.ofRows
private theorem box27679_2_gram85_left_eq : splitChild? row27679Orientation.signs box27679_2_gram79_right 0 0 3 4 (154070134161863) false = box27679_2_gram85_left := by decide +kernel

private def box27679_2_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram79_right 0 0 3 4 (154070134161863) true).map Grid.toRows)
private def box27679_2_gram85_right : Option (Grid 12) := box27679_2_gram85_rightRows.map Grid.ofRows
private theorem box27679_2_gram85_right_eq : splitChild? row27679Orientation.signs box27679_2_gram79_right 0 0 3 4 (154070134161863) true = box27679_2_gram85_right := by decide +kernel

private def box27679_2_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram85_left.bind (run row27679Orientation.signs 29 0x716575a3a371a321a17575a3a387a132a821a387a165a673a821a3976197a3878273217375637632974132709740817391439043734170414031))).map Grid.toRows)
private def box27679_2_gram86_run0 : Option (Grid 12) := box27679_2_gram86_run0Rows.map Grid.ofRows
private theorem box27679_2_gram86_run0_eq : (box27679_2_gram85_left.bind (run row27679Orientation.signs 29 0x716575a3a371a321a17575a3a387a132a821a387a165a673a821a3976197a3878273217375637632974132709740817391439043734170414031)) = box27679_2_gram86_run0 := by decide +kernel

private theorem box27679_2_gram86_run : box27679_2_gram85_left.bind (run row27679Orientation.signs 29 0x716575a3a371a321a17575a3a387a132a821a387a165a673a821a3976197a3878273217375637632974132709740817391439043734170414031) = box27679_2_gram86_run0 :=
  box27679_2_gram86_run0_eq

def box27679_2_gram86 : Tree 12 := .close 29 0x716575a3a371a321a17575a3a387a132a821a387a165a673a821a3976197a3878273217375637632974132709740817391439043734170414031
private theorem box27679_2_gram86_checked : box27679_2_gram86.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram85_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram86_run (by decide +kernel)

private def box27679_2_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram85_right.bind (run row27679Orientation.signs 31 0x716575a3a352a371a341a387a187a132a471a821a387a165a673a821a3976197a387a1758273217375635263763297413270914091439043734170414031))).map Grid.toRows)
private def box27679_2_gram87_run0 : Option (Grid 12) := box27679_2_gram87_run0Rows.map Grid.ofRows
private theorem box27679_2_gram87_run0_eq : (box27679_2_gram85_right.bind (run row27679Orientation.signs 31 0x716575a3a352a371a341a387a187a132a471a821a387a165a673a821a3976197a387a1758273217375635263763297413270914091439043734170414031)) = box27679_2_gram87_run0 := by decide +kernel

private theorem box27679_2_gram87_run : box27679_2_gram85_right.bind (run row27679Orientation.signs 31 0x716575a3a352a371a341a387a187a132a471a821a387a165a673a821a3976197a387a1758273217375635263763297413270914091439043734170414031) = box27679_2_gram87_run0 :=
  box27679_2_gram87_run0_eq

def box27679_2_gram87 : Tree 12 := .close 31 0x716575a3a352a371a341a387a187a132a471a821a387a165a673a821a3976197a387a1758273217375635263763297413270914091439043734170414031
private theorem box27679_2_gram87_checked : box27679_2_gram87.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram85_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram87_run (by decide +kernel)

def box27679_2_gram85 : Tree 12 := .split 0 0x0 3 4 (154070134161863) box27679_2_gram86 box27679_2_gram87
private theorem box27679_2_gram85_checked : box27679_2_gram85.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram79_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram85_run box27679_2_gram85_left_eq box27679_2_gram85_right_eq box27679_2_gram86_checked box27679_2_gram87_checked

def box27679_2_gram79 : Tree 12 := .split 2 0x70317341 1 7 (-90839895924028) box27679_2_gram80 box27679_2_gram85
private theorem box27679_2_gram79_checked : box27679_2_gram79.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram71_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram79_run box27679_2_gram79_left_eq box27679_2_gram79_right_eq box27679_2_gram80_checked box27679_2_gram85_checked

def box27679_2_gram71 : Tree 12 := .split 0 0x0 3 4 (143904922822373) box27679_2_gram72 box27679_2_gram79
private theorem box27679_2_gram71_checked : box27679_2_gram71.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram70_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram71_run box27679_2_gram71_left_eq box27679_2_gram71_right_eq box27679_2_gram72_checked box27679_2_gram79_checked

private theorem box27679_2_gram88_run : box27679_2_gram70_right.bind (run row27679Orientation.signs 0 0x0) = box27679_2_gram70_right :=
  run_from_zero row27679Orientation.signs 0 box27679_2_gram70_right

private def box27679_2_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram70_right 0 0 3 4 (143904922822373) false).map Grid.toRows)
private def box27679_2_gram88_left : Option (Grid 12) := box27679_2_gram88_leftRows.map Grid.ofRows
private theorem box27679_2_gram88_left_eq : splitChild? row27679Orientation.signs box27679_2_gram70_right 0 0 3 4 (143904922822373) false = box27679_2_gram88_left := by decide +kernel

private def box27679_2_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram70_right 0 0 3 4 (143904922822373) true).map Grid.toRows)
private def box27679_2_gram88_right : Option (Grid 12) := box27679_2_gram88_rightRows.map Grid.ofRows
private theorem box27679_2_gram88_right_eq : splitChild? row27679Orientation.signs box27679_2_gram70_right 0 0 3 4 (143904922822373) true = box27679_2_gram88_right := by decide +kernel

private theorem box27679_2_gram89_run : box27679_2_gram88_left.bind (run row27679Orientation.signs 0 0x0) = box27679_2_gram88_left :=
  run_from_zero row27679Orientation.signs 0 box27679_2_gram88_left

private def box27679_2_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram88_left 0 0 1 7 (-69386648495416) false).map Grid.toRows)
private def box27679_2_gram89_left : Option (Grid 12) := box27679_2_gram89_leftRows.map Grid.ofRows
private theorem box27679_2_gram89_left_eq : splitChild? row27679Orientation.signs box27679_2_gram88_left 0 0 1 7 (-69386648495416) false = box27679_2_gram89_left := by decide +kernel

private def box27679_2_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram88_left 0 0 1 7 (-69386648495416) true).map Grid.toRows)
private def box27679_2_gram89_right : Option (Grid 12) := box27679_2_gram89_rightRows.map Grid.ofRows
private theorem box27679_2_gram89_right_eq : splitChild? row27679Orientation.signs box27679_2_gram88_left 0 0 1 7 (-69386648495416) true = box27679_2_gram89_right := by decide +kernel

private def box27679_2_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram89_left.bind (run row27679Orientation.signs 3 0x703182717341))).map Grid.toRows)
private def box27679_2_gram90_run0 : Option (Grid 12) := box27679_2_gram90_run0Rows.map Grid.ofRows
private theorem box27679_2_gram90_run0_eq : (box27679_2_gram89_left.bind (run row27679Orientation.signs 3 0x703182717341)) = box27679_2_gram90_run0 := by decide +kernel

private theorem box27679_2_gram90_run : box27679_2_gram89_left.bind (run row27679Orientation.signs 3 0x703182717341) = box27679_2_gram90_run0 :=
  box27679_2_gram90_run0_eq

private def box27679_2_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram90_run0 0 0 3 4 (133739711482883) false).map Grid.toRows)
private def box27679_2_gram90_left : Option (Grid 12) := box27679_2_gram90_leftRows.map Grid.ofRows
private theorem box27679_2_gram90_left_eq : splitChild? row27679Orientation.signs box27679_2_gram90_run0 0 0 3 4 (133739711482883) false = box27679_2_gram90_left := by decide +kernel

private def box27679_2_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram90_run0 0 0 3 4 (133739711482883) true).map Grid.toRows)
private def box27679_2_gram90_right : Option (Grid 12) := box27679_2_gram90_rightRows.map Grid.ofRows
private theorem box27679_2_gram90_right_eq : splitChild? row27679Orientation.signs box27679_2_gram90_run0 0 0 3 4 (133739711482883) true = box27679_2_gram90_right := by decide +kernel

private def box27679_2_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram90_left.bind (run row27679Orientation.signs 32 0x706276817051504186b961856094b684819375838573985386538453645398438543758154818621218085ba75ba86b9b58485438043b7815481a871847185baa8b76197a187b1848193827386539843a182b781b57184718541218032707620a8b7b184819382739843b5436043b78195718471547197417031327098406493b193b783817380737563b64391439043804373417041643154314031))).map Grid.toRows)
private def box27679_2_gram91_run0 : Option (Grid 12) := box27679_2_gram91_run0Rows.map Grid.ofRows
private theorem box27679_2_gram91_run0_eq : (box27679_2_gram90_left.bind (run row27679Orientation.signs 32 0x706276817051504186b961856094b684819375838573985386538453645398438543758154818621218085ba75ba86b9b58485438043b7815481a871847185baa8b76197a187b1848193827386539843a182b781b57184718541218032707620a8b7b184819382739843b5436043b78195718471547197417031327098406493b193b783817380737563b64391439043804373417041643154314031)) = box27679_2_gram91_run0 := by decide +kernel

private def box27679_2_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram91_run0.bind (run row27679Orientation.signs 32 0x706276817051504186b961856094b684819375838573985386538453645398438543758154818621218085ba75ba86b9b58485438043b7815481a871847185baa8b76197a187b1848193827386539843a182b781b571847185412180))).map Grid.toRows)
private def box27679_2_gram91_run32 : Option (Grid 12) := box27679_2_gram91_run32Rows.map Grid.ofRows
private theorem box27679_2_gram91_run32_eq : (box27679_2_gram91_run0.bind (run row27679Orientation.signs 32 0x706276817051504186b961856094b684819375838573985386538453645398438543758154818621218085ba75ba86b9b58485438043b7815481a871847185baa8b76197a187b1848193827386539843a182b781b571847185412180)) = box27679_2_gram91_run32 := by decide +kernel

private def box27679_2_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram91_run32.bind (run row27679Orientation.signs 14 0x706276817051504186b961856094b684819375838573985386538453))).map Grid.toRows)
private def box27679_2_gram91_run64 : Option (Grid 12) := box27679_2_gram91_run64Rows.map Grid.ofRows
private theorem box27679_2_gram91_run64_eq : (box27679_2_gram91_run32.bind (run row27679Orientation.signs 14 0x706276817051504186b961856094b684819375838573985386538453)) = box27679_2_gram91_run64 := by decide +kernel

private theorem box27679_2_gram91_run : box27679_2_gram90_left.bind (run row27679Orientation.signs 78 0x706276817051504186b961856094b684819375838573985386538453645398438543758154818621218085ba75ba86b9b58485438043b7815481a871847185baa8b76197a187b1848193827386539843a182b781b57184718541218032707620a8b7b184819382739843b5436043b78195718471547197417031327098406493b193b783817380737563b64391439043804373417041643154314031) = box27679_2_gram91_run64 :=
  run_from_eq row27679Orientation.signs 32 46 0x706276817051504186b961856094b684819375838573985386538453645398438543758154818621218085ba75ba86b9b58485438043b7815481a871847185baa8b76197a187b1848193827386539843a182b781b57184718541218032707620a8b7b184819382739843b5436043b78195718471547197417031327098406493b193b783817380737563b64391439043804373417041643154314031 box27679_2_gram91_run0_eq (run_from_eq row27679Orientation.signs 32 14 0x706276817051504186b961856094b684819375838573985386538453645398438543758154818621218085ba75ba86b9b58485438043b7815481a871847185baa8b76197a187b1848193827386539843a182b781b571847185412180 box27679_2_gram91_run32_eq (box27679_2_gram91_run64_eq))

def box27679_2_gram91 : Tree 12 := .close 78 0x706276817051504186b961856094b684819375838573985386538453645398438543758154818621218085ba75ba86b9b58485438043b7815481a871847185baa8b76197a187b1848193827386539843a182b781b57184718541218032707620a8b7b184819382739843b5436043b78195718471547197417031327098406493b193b783817380737563b64391439043804373417041643154314031
private theorem box27679_2_gram91_checked : box27679_2_gram91.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram90_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram91_run (by decide +kernel)

private def box27679_2_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram90_right.bind (run row27679Orientation.signs 32 0x976161a7a176a175617575a3a653a387a863a65386b9a3878673b6718671a897a3976197756386727632b781974132709840b193b783817380737653984391439043734170414031))).map Grid.toRows)
private def box27679_2_gram92_run0 : Option (Grid 12) := box27679_2_gram92_run0Rows.map Grid.ofRows
private theorem box27679_2_gram92_run0_eq : (box27679_2_gram90_right.bind (run row27679Orientation.signs 32 0x976161a7a176a175617575a3a653a387a863a65386b9a3878673b6718671a897a3976197756386727632b781974132709840b193b783817380737653984391439043734170414031)) = box27679_2_gram92_run0 := by decide +kernel

private def box27679_2_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram92_run0.bind (run row27679Orientation.signs 4 0x976161a7a176a175))).map Grid.toRows)
private def box27679_2_gram92_run32 : Option (Grid 12) := box27679_2_gram92_run32Rows.map Grid.ofRows
private theorem box27679_2_gram92_run32_eq : (box27679_2_gram92_run0.bind (run row27679Orientation.signs 4 0x976161a7a176a175)) = box27679_2_gram92_run32 := by decide +kernel

private theorem box27679_2_gram92_run : box27679_2_gram90_right.bind (run row27679Orientation.signs 36 0x976161a7a176a175617575a3a653a387a863a65386b9a3878673b6718671a897a3976197756386727632b781974132709840b193b783817380737653984391439043734170414031) = box27679_2_gram92_run32 :=
  run_from_eq row27679Orientation.signs 32 4 0x976161a7a176a175617575a3a653a387a863a65386b9a3878673b6718671a897a3976197756386727632b781974132709840b193b783817380737653984391439043734170414031 box27679_2_gram92_run0_eq (box27679_2_gram92_run32_eq)

def box27679_2_gram92 : Tree 12 := .close 36 0x976161a7a176a175617575a3a653a387a863a65386b9a3878673b6718671a897a3976197756386727632b781974132709840b193b783817380737653984391439043734170414031
private theorem box27679_2_gram92_checked : box27679_2_gram92.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram90_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram92_run (by decide +kernel)

def box27679_2_gram90 : Tree 12 := .split 3 0x703182717341 3 4 (133739711482883) box27679_2_gram91 box27679_2_gram92
private theorem box27679_2_gram90_checked : box27679_2_gram90.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram89_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram90_run box27679_2_gram90_left_eq box27679_2_gram90_right_eq box27679_2_gram91_checked box27679_2_gram92_checked

private def box27679_2_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram89_right.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_2_gram93_run0 : Option (Grid 12) := box27679_2_gram93_run0Rows.map Grid.ofRows
private theorem box27679_2_gram93_run0_eq : (box27679_2_gram89_right.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_2_gram93_run0 := by decide +kernel

private theorem box27679_2_gram93_run : box27679_2_gram89_right.bind (run row27679Orientation.signs 2 0x70317341) = box27679_2_gram93_run0 :=
  box27679_2_gram93_run0_eq

private def box27679_2_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram93_run0 0 0 3 4 (133739711482883) false).map Grid.toRows)
private def box27679_2_gram93_left : Option (Grid 12) := box27679_2_gram93_leftRows.map Grid.ofRows
private theorem box27679_2_gram93_left_eq : splitChild? row27679Orientation.signs box27679_2_gram93_run0 0 0 3 4 (133739711482883) false = box27679_2_gram93_left := by decide +kernel

private def box27679_2_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram93_run0 0 0 3 4 (133739711482883) true).map Grid.toRows)
private def box27679_2_gram93_right : Option (Grid 12) := box27679_2_gram93_rightRows.map Grid.ofRows
private theorem box27679_2_gram93_right_eq : splitChild? row27679Orientation.signs box27679_2_gram93_run0 0 0 3 4 (133739711482883) true = box27679_2_gram93_right := by decide +kernel

private def box27679_2_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram93_left.bind (run row27679Orientation.signs 32 0x218661757583867386537653758186718571827176212130762085ba86b960a9619732a66094a653a971a871b571a387a187a087a17575a3a8b7a3878653b7817620a897a397a0978193984397418541703132709840b1937563b643914390438043604373417041643154314031))).map Grid.toRows)
private def box27679_2_gram94_run0 : Option (Grid 12) := box27679_2_gram94_run0Rows.map Grid.ofRows
private theorem box27679_2_gram94_run0_eq : (box27679_2_gram93_left.bind (run row27679Orientation.signs 32 0x218661757583867386537653758186718571827176212130762085ba86b960a9619732a66094a653a971a871b571a387a187a087a17575a3a8b7a3878653b7817620a897a397a0978193984397418541703132709840b1937563b643914390438043604373417041643154314031)) = box27679_2_gram94_run0 := by decide +kernel

private def box27679_2_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram94_run0.bind (run row27679Orientation.signs 23 0x218661757583867386537653758186718571827176212130762085ba86b960a9619732a66094a653a971a871b571))).map Grid.toRows)
private def box27679_2_gram94_run32 : Option (Grid 12) := box27679_2_gram94_run32Rows.map Grid.ofRows
private theorem box27679_2_gram94_run32_eq : (box27679_2_gram94_run0.bind (run row27679Orientation.signs 23 0x218661757583867386537653758186718571827176212130762085ba86b960a9619732a66094a653a971a871b571)) = box27679_2_gram94_run32 := by decide +kernel

private theorem box27679_2_gram94_run : box27679_2_gram93_left.bind (run row27679Orientation.signs 55 0x218661757583867386537653758186718571827176212130762085ba86b960a9619732a66094a653a971a871b571a387a187a087a17575a3a8b7a3878653b7817620a897a397a0978193984397418541703132709840b1937563b643914390438043604373417041643154314031) = box27679_2_gram94_run32 :=
  run_from_eq row27679Orientation.signs 32 23 0x218661757583867386537653758186718571827176212130762085ba86b960a9619732a66094a653a971a871b571a387a187a087a17575a3a8b7a3878653b7817620a897a397a0978193984397418541703132709840b1937563b643914390438043604373417041643154314031 box27679_2_gram94_run0_eq (box27679_2_gram94_run32_eq)

def box27679_2_gram94 : Tree 12 := .close 55 0x218661757583867386537653758186718571827176212130762085ba86b960a9619732a66094a653a971a871b571a387a187a087a17575a3a8b7a3878653b7817620a897a397a0978193984397418541703132709840b1937563b643914390438043604373417041643154314031
private theorem box27679_2_gram94_checked : box27679_2_gram94.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram93_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram94_run (by decide +kernel)

private def box27679_2_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram93_right.bind (run row27679Orientation.signs 28 0x61a7a187a175617575a3a6737563a6535341a387a8325471a3976197a387a8b4a47382737563763297413270a38776539143734170414031))).map Grid.toRows)
private def box27679_2_gram95_run0 : Option (Grid 12) := box27679_2_gram95_run0Rows.map Grid.ofRows
private theorem box27679_2_gram95_run0_eq : (box27679_2_gram93_right.bind (run row27679Orientation.signs 28 0x61a7a187a175617575a3a6737563a6535341a387a8325471a3976197a387a8b4a47382737563763297413270a38776539143734170414031)) = box27679_2_gram95_run0 := by decide +kernel

private theorem box27679_2_gram95_run : box27679_2_gram93_right.bind (run row27679Orientation.signs 28 0x61a7a187a175617575a3a6737563a6535341a387a8325471a3976197a387a8b4a47382737563763297413270a38776539143734170414031) = box27679_2_gram95_run0 :=
  box27679_2_gram95_run0_eq

def box27679_2_gram95 : Tree 12 := .close 28 0x61a7a187a175617575a3a6737563a6535341a387a8325471a3976197a387a8b4a47382737563763297413270a38776539143734170414031
private theorem box27679_2_gram95_checked : box27679_2_gram95.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram93_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram95_run (by decide +kernel)

def box27679_2_gram93 : Tree 12 := .split 2 0x70317341 3 4 (133739711482883) box27679_2_gram94 box27679_2_gram95
private theorem box27679_2_gram93_checked : box27679_2_gram93.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram89_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram93_run box27679_2_gram93_left_eq box27679_2_gram93_right_eq box27679_2_gram94_checked box27679_2_gram95_checked

def box27679_2_gram89 : Tree 12 := .split 0 0x0 1 7 (-69386648495416) box27679_2_gram90 box27679_2_gram93
private theorem box27679_2_gram89_checked : box27679_2_gram89.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram88_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram89_run box27679_2_gram89_left_eq box27679_2_gram89_right_eq box27679_2_gram90_checked box27679_2_gram93_checked

private def box27679_2_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram88_right.bind (run row27679Orientation.signs 9 0xb19370319140b384b0839143804373414031))).map Grid.toRows)
private def box27679_2_gram96_run0 : Option (Grid 12) := box27679_2_gram96_run0Rows.map Grid.ofRows
private theorem box27679_2_gram96_run0_eq : (box27679_2_gram88_right.bind (run row27679Orientation.signs 9 0xb19370319140b384b0839143804373414031)) = box27679_2_gram96_run0 := by decide +kernel

private theorem box27679_2_gram96_run : box27679_2_gram88_right.bind (run row27679Orientation.signs 9 0xb19370319140b384b0839143804373414031) = box27679_2_gram96_run0 :=
  box27679_2_gram96_run0_eq

private def box27679_2_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram96_run0 0 0 1 7 (-69386648495416) false).map Grid.toRows)
private def box27679_2_gram96_left : Option (Grid 12) := box27679_2_gram96_leftRows.map Grid.ofRows
private theorem box27679_2_gram96_left_eq : splitChild? row27679Orientation.signs box27679_2_gram96_run0 0 0 1 7 (-69386648495416) false = box27679_2_gram96_left := by decide +kernel

private def box27679_2_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram96_run0 0 0 1 7 (-69386648495416) true).map Grid.toRows)
private def box27679_2_gram96_right : Option (Grid 12) := box27679_2_gram96_rightRows.map Grid.ofRows
private theorem box27679_2_gram96_right_eq : splitChild? row27679Orientation.signs box27679_2_gram96_run0 0 0 1 7 (-69386648495416) true = box27679_2_gram96_right := by decide +kernel

private theorem box27679_2_gram97_run : box27679_2_gram96_left.bind (run row27679Orientation.signs 0 0x0) = box27679_2_gram96_left :=
  run_from_zero row27679Orientation.signs 0 box27679_2_gram96_left

private def box27679_2_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram96_left 0 0 3 4 (154070134161863) false).map Grid.toRows)
private def box27679_2_gram97_left : Option (Grid 12) := box27679_2_gram97_leftRows.map Grid.ofRows
private theorem box27679_2_gram97_left_eq : splitChild? row27679Orientation.signs box27679_2_gram96_left 0 0 3 4 (154070134161863) false = box27679_2_gram97_left := by decide +kernel

private def box27679_2_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram96_left 0 0 3 4 (154070134161863) true).map Grid.toRows)
private def box27679_2_gram97_right : Option (Grid 12) := box27679_2_gram97_rightRows.map Grid.ofRows
private theorem box27679_2_gram97_right_eq : splitChild? row27679Orientation.signs box27679_2_gram96_left 0 0 3 4 (154070134161863) true = box27679_2_gram97_right := by decide +kernel

private def box27679_2_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram97_left.bind (run row27679Orientation.signs 25 0x73a5a36575a375635341a387a6735471a821a397a387a1758273217375637632974132709140817391439043734170414031))).map Grid.toRows)
private def box27679_2_gram98_run0 : Option (Grid 12) := box27679_2_gram98_run0Rows.map Grid.ofRows
private theorem box27679_2_gram98_run0_eq : (box27679_2_gram97_left.bind (run row27679Orientation.signs 25 0x73a5a36575a375635341a387a6735471a821a397a387a1758273217375637632974132709140817391439043734170414031)) = box27679_2_gram98_run0 := by decide +kernel

private theorem box27679_2_gram98_run : box27679_2_gram97_left.bind (run row27679Orientation.signs 25 0x73a5a36575a375635341a387a6735471a821a397a387a1758273217375637632974132709140817391439043734170414031) = box27679_2_gram98_run0 :=
  box27679_2_gram98_run0_eq

def box27679_2_gram98 : Tree 12 := .close 25 0x73a5a36575a375635341a387a6735471a821a397a387a1758273217375637632974132709140817391439043734170414031
private theorem box27679_2_gram98_checked : box27679_2_gram98.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram97_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram98_run (by decide +kernel)

private def box27679_2_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram97_right.bind (run row27679Orientation.signs 31 0x31a7a387a18773a5a175a36575a375635341a821a387a165a6735471a897a397827361732173756376329871974132709140a38791439043734170414031))).map Grid.toRows)
private def box27679_2_gram99_run0 : Option (Grid 12) := box27679_2_gram99_run0Rows.map Grid.ofRows
private theorem box27679_2_gram99_run0_eq : (box27679_2_gram97_right.bind (run row27679Orientation.signs 31 0x31a7a387a18773a5a175a36575a375635341a821a387a165a6735471a897a397827361732173756376329871974132709140a38791439043734170414031)) = box27679_2_gram99_run0 := by decide +kernel

private theorem box27679_2_gram99_run : box27679_2_gram97_right.bind (run row27679Orientation.signs 31 0x31a7a387a18773a5a175a36575a375635341a821a387a165a6735471a897a397827361732173756376329871974132709140a38791439043734170414031) = box27679_2_gram99_run0 :=
  box27679_2_gram99_run0_eq

def box27679_2_gram99 : Tree 12 := .close 31 0x31a7a387a18773a5a175a36575a375635341a821a387a165a6735471a897a397827361732173756376329871974132709140a38791439043734170414031
private theorem box27679_2_gram99_checked : box27679_2_gram99.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram97_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram99_run (by decide +kernel)

def box27679_2_gram97 : Tree 12 := .split 0 0x0 3 4 (154070134161863) box27679_2_gram98 box27679_2_gram99
private theorem box27679_2_gram97_checked : box27679_2_gram97.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram96_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram97_run box27679_2_gram97_left_eq box27679_2_gram97_right_eq box27679_2_gram98_checked box27679_2_gram99_checked

private def box27679_2_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram96_right.bind (run row27679Orientation.signs 11 0x5471a8b775637632b7813270b740b084765373417041))).map Grid.toRows)
private def box27679_2_gram100_run0 : Option (Grid 12) := box27679_2_gram100_run0Rows.map Grid.ofRows
private theorem box27679_2_gram100_run0_eq : (box27679_2_gram96_right.bind (run row27679Orientation.signs 11 0x5471a8b775637632b7813270b740b084765373417041)) = box27679_2_gram100_run0 := by decide +kernel

private theorem box27679_2_gram100_run : box27679_2_gram96_right.bind (run row27679Orientation.signs 11 0x5471a8b775637632b7813270b740b084765373417041) = box27679_2_gram100_run0 :=
  box27679_2_gram100_run0_eq

private def box27679_2_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram100_run0 0 0 3 4 (154070134161863) false).map Grid.toRows)
private def box27679_2_gram100_left : Option (Grid 12) := box27679_2_gram100_leftRows.map Grid.ofRows
private theorem box27679_2_gram100_left_eq : splitChild? row27679Orientation.signs box27679_2_gram100_run0 0 0 3 4 (154070134161863) false = box27679_2_gram100_left := by decide +kernel

private def box27679_2_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram100_run0 0 0 3 4 (154070134161863) true).map Grid.toRows)
private def box27679_2_gram100_right : Option (Grid 12) := box27679_2_gram100_rightRows.map Grid.ofRows
private theorem box27679_2_gram100_right_eq : splitChild? row27679Orientation.signs box27679_2_gram100_run0 0 0 3 4 (154070134161863) true = box27679_2_gram100_right := by decide +kernel

private def box27679_2_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram100_left.bind (run row27679Orientation.signs 18 0x73a5a365a67375635341a3977632547197413270a3877563914376327341534170414031))).map Grid.toRows)
private def box27679_2_gram101_run0 : Option (Grid 12) := box27679_2_gram101_run0Rows.map Grid.ofRows
private theorem box27679_2_gram101_run0_eq : (box27679_2_gram100_left.bind (run row27679Orientation.signs 18 0x73a5a365a67375635341a3977632547197413270a3877563914376327341534170414031)) = box27679_2_gram101_run0 := by decide +kernel

private theorem box27679_2_gram101_run : box27679_2_gram100_left.bind (run row27679Orientation.signs 18 0x73a5a365a67375635341a3977632547197413270a3877563914376327341534170414031) = box27679_2_gram101_run0 :=
  box27679_2_gram101_run0_eq

def box27679_2_gram101 : Tree 12 := .close 18 0x73a5a365a67375635341a3977632547197413270a3877563914376327341534170414031
private theorem box27679_2_gram101_checked : box27679_2_gram101.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram100_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram101_run (by decide +kernel)

private def box27679_2_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram100_right.bind (run row27679Orientation.signs 22 0xa871a821213081a7a17575a375635341a39776325471974132709140a3877563914390437632734170414031))).map Grid.toRows)
private def box27679_2_gram102_run0 : Option (Grid 12) := box27679_2_gram102_run0Rows.map Grid.ofRows
private theorem box27679_2_gram102_run0_eq : (box27679_2_gram100_right.bind (run row27679Orientation.signs 22 0xa871a821213081a7a17575a375635341a39776325471974132709140a3877563914390437632734170414031)) = box27679_2_gram102_run0 := by decide +kernel

private theorem box27679_2_gram102_run : box27679_2_gram100_right.bind (run row27679Orientation.signs 22 0xa871a821213081a7a17575a375635341a39776325471974132709140a3877563914390437632734170414031) = box27679_2_gram102_run0 :=
  box27679_2_gram102_run0_eq

def box27679_2_gram102 : Tree 12 := .close 22 0xa871a821213081a7a17575a375635341a39776325471974132709140a3877563914390437632734170414031
private theorem box27679_2_gram102_checked : box27679_2_gram102.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram100_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram102_run (by decide +kernel)

def box27679_2_gram100 : Tree 12 := .split 11 0x5471a8b775637632b7813270b740b084765373417041 3 4 (154070134161863) box27679_2_gram101 box27679_2_gram102
private theorem box27679_2_gram100_checked : box27679_2_gram100.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram96_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram100_run box27679_2_gram100_left_eq box27679_2_gram100_right_eq box27679_2_gram101_checked box27679_2_gram102_checked

def box27679_2_gram96 : Tree 12 := .split 9 0xb19370319140b384b0839143804373414031 1 7 (-69386648495416) box27679_2_gram97 box27679_2_gram100
private theorem box27679_2_gram96_checked : box27679_2_gram96.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram88_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram96_run box27679_2_gram96_left_eq box27679_2_gram96_right_eq box27679_2_gram97_checked box27679_2_gram100_checked

def box27679_2_gram88 : Tree 12 := .split 0 0x0 3 4 (143904922822373) box27679_2_gram89 box27679_2_gram96
private theorem box27679_2_gram88_checked : box27679_2_gram88.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram70_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram88_run box27679_2_gram88_left_eq box27679_2_gram88_right_eq box27679_2_gram89_checked box27679_2_gram96_checked

def box27679_2_gram70 : Tree 12 := .split 1 0xb184 1 7 (-80113272209722) box27679_2_gram71 box27679_2_gram88
theorem box27679_2_gram70_checked : box27679_2_gram70.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram69_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram70_run box27679_2_gram70_left_eq box27679_2_gram70_right_eq box27679_2_gram71_checked box27679_2_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
