module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.Bounds

/-! # Gram checks for row 27679 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_4_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram72_left.bind (run row27679Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27679_4_gram73_run0 : Option (Grid 12) := box27679_4_gram73_run0Rows.map Grid.ofRows
private theorem box27679_4_gram73_run0_eq : (box27679_4_gram72_left.bind (run row27679Orientation.signs 1 0x8271)) = box27679_4_gram73_run0 := by decide +kernel

private theorem box27679_4_gram73_run : box27679_4_gram72_left.bind (run row27679Orientation.signs 1 0x8271) = box27679_4_gram73_run0 :=
  box27679_4_gram73_run0_eq

private def box27679_4_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram73_run0 0 0 3 4 (144928142135798) false).map Grid.toRows)
private def box27679_4_gram73_left : Option (Grid 12) := box27679_4_gram73_leftRows.map Grid.ofRows
private theorem box27679_4_gram73_left_eq : splitChild? row27679Orientation.signs box27679_4_gram73_run0 0 0 3 4 (144928142135798) false = box27679_4_gram73_left := by decide +kernel

private def box27679_4_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram73_run0 0 0 3 4 (144928142135798) true).map Grid.toRows)
private def box27679_4_gram73_right : Option (Grid 12) := box27679_4_gram73_rightRows.map Grid.ofRows
private theorem box27679_4_gram73_right_eq : splitChild? row27679Orientation.signs box27679_4_gram73_run0 0 0 3 4 (144928142135798) true = box27679_4_gram73_right := by decide +kernel

private def box27679_4_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram73_left.bind (run row27679Orientation.signs 3 0x804354314031))).map Grid.toRows)
private def box27679_4_gram74_run0 : Option (Grid 12) := box27679_4_gram74_run0Rows.map Grid.ofRows
private theorem box27679_4_gram74_run0_eq : (box27679_4_gram73_left.bind (run row27679Orientation.signs 3 0x804354314031)) = box27679_4_gram74_run0 := by decide +kernel

private theorem box27679_4_gram74_run : box27679_4_gram73_left.bind (run row27679Orientation.signs 3 0x804354314031) = box27679_4_gram74_run0 :=
  box27679_4_gram74_run0_eq

private def box27679_4_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram74_run0 0 0 1 7 (-90617283307739) false).map Grid.toRows)
private def box27679_4_gram74_left : Option (Grid 12) := box27679_4_gram74_leftRows.map Grid.ofRows
private theorem box27679_4_gram74_left_eq : splitChild? row27679Orientation.signs box27679_4_gram74_run0 0 0 1 7 (-90617283307739) false = box27679_4_gram74_left := by decide +kernel

private def box27679_4_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram74_run0 0 0 1 7 (-90617283307739) true).map Grid.toRows)
private def box27679_4_gram74_right : Option (Grid 12) := box27679_4_gram74_rightRows.map Grid.ofRows
private theorem box27679_4_gram74_right_eq : splitChild? row27679Orientation.signs box27679_4_gram74_run0 0 0 1 7 (-90617283307739) true = box27679_4_gram74_right := by decide +kernel

private def box27679_4_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram74_left.bind (run row27679Orientation.signs 19 0x21733210a8972173974032102173547170319840321021738073756382719741754173417041))).map Grid.toRows)
private def box27679_4_gram75_run0 : Option (Grid 12) := box27679_4_gram75_run0Rows.map Grid.ofRows
private theorem box27679_4_gram75_run0_eq : (box27679_4_gram74_left.bind (run row27679Orientation.signs 19 0x21733210a8972173974032102173547170319840321021738073756382719741754173417041)) = box27679_4_gram75_run0 := by decide +kernel

private theorem box27679_4_gram75_run : box27679_4_gram74_left.bind (run row27679Orientation.signs 19 0x21733210a8972173974032102173547170319840321021738073756382719741754173417041) = box27679_4_gram75_run0 :=
  box27679_4_gram75_run0_eq

private def box27679_4_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram75_run0 0 0 3 4 (134810322046235) false).map Grid.toRows)
private def box27679_4_gram75_left : Option (Grid 12) := box27679_4_gram75_leftRows.map Grid.ofRows
private theorem box27679_4_gram75_left_eq : splitChild? row27679Orientation.signs box27679_4_gram75_run0 0 0 3 4 (134810322046235) false = box27679_4_gram75_left := by decide +kernel

private def box27679_4_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram75_run0 0 0 3 4 (134810322046235) true).map Grid.toRows)
private def box27679_4_gram75_right : Option (Grid 12) := box27679_4_gram75_rightRows.map Grid.ofRows
private theorem box27679_4_gram75_right_eq : splitChild? row27679Orientation.signs box27679_4_gram75_run0 0 0 3 4 (134810322046235) true = box27679_4_gram75_right := by decide +kernel

private def box27679_4_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram75_left.bind (run row27679Orientation.signs 32 0x803181a7a17575a38043a8718471a851a387a187a1748193a4539843548184718541534185a7a897a397a38781939873a47354719741a821984021303210a3878273817321738073756398439143327175417341534154313210))).map Grid.toRows)
private def box27679_4_gram76_run0 : Option (Grid 12) := box27679_4_gram76_run0Rows.map Grid.ofRows
private theorem box27679_4_gram76_run0_eq : (box27679_4_gram75_left.bind (run row27679Orientation.signs 32 0x803181a7a17575a38043a8718471a851a387a187a1748193a4539843548184718541534185a7a897a397a38781939873a47354719741a821984021303210a3878273817321738073756398439143327175417341534154313210)) = box27679_4_gram76_run0 := by decide +kernel

private def box27679_4_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram76_run0.bind (run row27679Orientation.signs 13 0x803181a7a17575a38043a8718471a851a387a187a1748193a453))).map Grid.toRows)
private def box27679_4_gram76_run32 : Option (Grid 12) := box27679_4_gram76_run32Rows.map Grid.ofRows
private theorem box27679_4_gram76_run32_eq : (box27679_4_gram76_run0.bind (run row27679Orientation.signs 13 0x803181a7a17575a38043a8718471a851a387a187a1748193a453)) = box27679_4_gram76_run32 := by decide +kernel

private theorem box27679_4_gram76_run : box27679_4_gram75_left.bind (run row27679Orientation.signs 45 0x803181a7a17575a38043a8718471a851a387a187a1748193a4539843548184718541534185a7a897a397a38781939873a47354719741a821984021303210a3878273817321738073756398439143327175417341534154313210) = box27679_4_gram76_run32 :=
  run_from_eq row27679Orientation.signs 32 13 0x803181a7a17575a38043a8718471a851a387a187a1748193a4539843548184718541534185a7a897a397a38781939873a47354719741a821984021303210a3878273817321738073756398439143327175417341534154313210 box27679_4_gram76_run0_eq (box27679_4_gram76_run32_eq)

def box27679_4_gram76 : Tree 12 := .close 45 0x803181a7a17575a38043a8718471a851a387a187a1748193a4539843548184718541534185a7a897a397a38781939873a47354719741a821984021303210a3878273817321738073756398439143327175417341534154313210
private theorem box27679_4_gram76_checked : box27679_4_gram76.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram75_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram76_run (by decide +kernel)

private def box27679_4_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram75_right.bind (run row27679Orientation.signs 32 0x907676a5a6759765609476a375a3a673645360a27092648195715471a051a34186217621219053a781a7a28792a6a475a17561759265a35476a375a352a3a673a653a453a871a4715471a371a341a940a387a287a187a0875296a17575a3a453a871a471a05153415041a387a187a8958573957185715471537185a7a17575a3a973a3879270a8978697a397619781939873827376329741327098409740807376539843914390438043734170414031))).map Grid.toRows)
private def box27679_4_gram77_run0 : Option (Grid 12) := box27679_4_gram77_run0Rows.map Grid.ofRows
private theorem box27679_4_gram77_run0_eq : (box27679_4_gram75_right.bind (run row27679Orientation.signs 32 0x907676a5a6759765609476a375a3a673645360a27092648195715471a051a34186217621219053a781a7a28792a6a475a17561759265a35476a375a352a3a673a653a453a871a4715471a371a341a940a387a287a187a0875296a17575a3a453a871a471a05153415041a387a187a8958573957185715471537185a7a17575a3a973a3879270a8978697a397619781939873827376329741327098409740807376539843914390438043734170414031)) = box27679_4_gram77_run0 := by decide +kernel

private def box27679_4_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram77_run0.bind (run row27679Orientation.signs 32 0x907676a5a6759765609476a375a3a673645360a27092648195715471a051a34186217621219053a781a7a28792a6a475a17561759265a35476a375a352a3a673a653a453a871a4715471a371a341a940a387a287a187a0875296a17575a3a453a871a471a05153415041a387a187a895))).map Grid.toRows)
private def box27679_4_gram77_run32 : Option (Grid 12) := box27679_4_gram77_run32Rows.map Grid.ofRows
private theorem box27679_4_gram77_run32_eq : (box27679_4_gram77_run0.bind (run row27679Orientation.signs 32 0x907676a5a6759765609476a375a3a673645360a27092648195715471a051a34186217621219053a781a7a28792a6a475a17561759265a35476a375a352a3a673a653a453a871a4715471a371a341a940a387a287a187a0875296a17575a3a453a871a471a05153415041a387a187a895)) = box27679_4_gram77_run32 := by decide +kernel

private def box27679_4_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram77_run32.bind (run row27679Orientation.signs 24 0x907676a5a6759765609476a375a3a673645360a27092648195715471a051a34186217621219053a781a7a28792a6a475))).map Grid.toRows)
private def box27679_4_gram77_run64 : Option (Grid 12) := box27679_4_gram77_run64Rows.map Grid.ofRows
private theorem box27679_4_gram77_run64_eq : (box27679_4_gram77_run32.bind (run row27679Orientation.signs 24 0x907676a5a6759765609476a375a3a673645360a27092648195715471a051a34186217621219053a781a7a28792a6a475)) = box27679_4_gram77_run64 := by decide +kernel

private theorem box27679_4_gram77_run : box27679_4_gram75_right.bind (run row27679Orientation.signs 88 0x907676a5a6759765609476a375a3a673645360a27092648195715471a051a34186217621219053a781a7a28792a6a475a17561759265a35476a375a352a3a673a653a453a871a4715471a371a341a940a387a287a187a0875296a17575a3a453a871a471a05153415041a387a187a8958573957185715471537185a7a17575a3a973a3879270a8978697a397619781939873827376329741327098409740807376539843914390438043734170414031) = box27679_4_gram77_run64 :=
  run_from_eq row27679Orientation.signs 32 56 0x907676a5a6759765609476a375a3a673645360a27092648195715471a051a34186217621219053a781a7a28792a6a475a17561759265a35476a375a352a3a673a653a453a871a4715471a371a341a940a387a287a187a0875296a17575a3a453a871a471a05153415041a387a187a8958573957185715471537185a7a17575a3a973a3879270a8978697a397619781939873827376329741327098409740807376539843914390438043734170414031 box27679_4_gram77_run0_eq (run_from_eq row27679Orientation.signs 32 24 0x907676a5a6759765609476a375a3a673645360a27092648195715471a051a34186217621219053a781a7a28792a6a475a17561759265a35476a375a352a3a673a653a453a871a4715471a371a341a940a387a287a187a0875296a17575a3a453a871a471a05153415041a387a187a895 box27679_4_gram77_run32_eq (box27679_4_gram77_run64_eq))

def box27679_4_gram77 : Tree 12 := .close 88 0x907676a5a6759765609476a375a3a673645360a27092648195715471a051a34186217621219053a781a7a28792a6a475a17561759265a35476a375a352a3a673a653a453a871a4715471a371a341a940a387a287a187a0875296a17575a3a453a871a471a05153415041a387a187a8958573957185715471537185a7a17575a3a973a3879270a8978697a397619781939873827376329741327098409740807376539843914390438043734170414031
private theorem box27679_4_gram77_checked : box27679_4_gram77.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram75_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram77_run (by decide +kernel)

def box27679_4_gram75 : Tree 12 := .split 19 0x21733210a8972173974032102173547170319840321021738073756382719741754173417041 3 4 (134810322046235) box27679_4_gram76 box27679_4_gram77
private theorem box27679_4_gram75_checked : box27679_4_gram75.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram74_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram75_run box27679_4_gram75_left_eq box27679_4_gram75_right_eq box27679_4_gram76_checked box27679_4_gram77_checked

private def box27679_4_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram74_right.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_4_gram78_run0 : Option (Grid 12) := box27679_4_gram78_run0Rows.map Grid.ofRows
private theorem box27679_4_gram78_run0_eq : (box27679_4_gram74_right.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_4_gram78_run0 := by decide +kernel

private theorem box27679_4_gram78_run : box27679_4_gram74_right.bind (run row27679Orientation.signs 2 0x70317341) = box27679_4_gram78_run0 :=
  box27679_4_gram78_run0_eq

private def box27679_4_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram78_run0 0 0 3 4 (134810322046235) false).map Grid.toRows)
private def box27679_4_gram78_left : Option (Grid 12) := box27679_4_gram78_leftRows.map Grid.ofRows
private theorem box27679_4_gram78_left_eq : splitChild? row27679Orientation.signs box27679_4_gram78_run0 0 0 3 4 (134810322046235) false = box27679_4_gram78_left := by decide +kernel

private def box27679_4_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram78_run0 0 0 3 4 (134810322046235) true).map Grid.toRows)
private def box27679_4_gram78_right : Option (Grid 12) := box27679_4_gram78_rightRows.map Grid.ofRows
private theorem box27679_4_gram78_right_eq : splitChild? row27679Orientation.signs box27679_4_gram78_run0 0 0 3 4 (134810322046235) true = box27679_4_gram78_right := by decide +kernel

private def box27679_4_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram78_left.bind (run row27679Orientation.signs 32 0x7063765360727062763275a17681738170517541327086b981a7a18771a573856185a1756094705481937583985364539843b64354815081957185718471534150418621218085baa187b584b38475a38193984380435481a8718471a851854185ba86b9a1b8a8b7a387b184819382739843b781b57184713270a897a3976197b18481939873b543b781847154719741863170319840b193b78381736173807375637653b64391439043754173417041643154314031))).map Grid.toRows)
private def box27679_4_gram79_run0 : Option (Grid 12) := box27679_4_gram79_run0Rows.map Grid.ofRows
private theorem box27679_4_gram79_run0_eq : (box27679_4_gram78_left.bind (run row27679Orientation.signs 32 0x7063765360727062763275a17681738170517541327086b981a7a18771a573856185a1756094705481937583985364539843b64354815081957185718471534150418621218085baa187b584b38475a38193984380435481a8718471a851854185ba86b9a1b8a8b7a387b184819382739843b781b57184713270a897a3976197b18481939873b543b781847154719741863170319840b193b78381736173807375637653b64391439043754173417041643154314031)) = box27679_4_gram79_run0 := by decide +kernel

private def box27679_4_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram79_run0.bind (run row27679Orientation.signs 32 0x7063765360727062763275a17681738170517541327086b981a7a18771a573856185a1756094705481937583985364539843b64354815081957185718471534150418621218085baa187b584b38475a38193984380435481a8718471a851854185ba86b9a1b8a8b7a387b184819382739843b781b571))).map Grid.toRows)
private def box27679_4_gram79_run32 : Option (Grid 12) := box27679_4_gram79_run32Rows.map Grid.ofRows
private theorem box27679_4_gram79_run32_eq : (box27679_4_gram79_run0.bind (run row27679Orientation.signs 32 0x7063765360727062763275a17681738170517541327086b981a7a18771a573856185a1756094705481937583985364539843b64354815081957185718471534150418621218085baa187b584b38475a38193984380435481a8718471a851854185ba86b9a1b8a8b7a387b184819382739843b781b571)) = box27679_4_gram79_run32 := by decide +kernel

private def box27679_4_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram79_run32.bind (run row27679Orientation.signs 27 0x7063765360727062763275a17681738170517541327086b981a7a18771a573856185a1756094705481937583985364539843b6435481))).map Grid.toRows)
private def box27679_4_gram79_run64 : Option (Grid 12) := box27679_4_gram79_run64Rows.map Grid.ofRows
private theorem box27679_4_gram79_run64_eq : (box27679_4_gram79_run32.bind (run row27679Orientation.signs 27 0x7063765360727062763275a17681738170517541327086b981a7a18771a573856185a1756094705481937583985364539843b6435481)) = box27679_4_gram79_run64 := by decide +kernel

private theorem box27679_4_gram79_run : box27679_4_gram78_left.bind (run row27679Orientation.signs 91 0x7063765360727062763275a17681738170517541327086b981a7a18771a573856185a1756094705481937583985364539843b64354815081957185718471534150418621218085baa187b584b38475a38193984380435481a8718471a851854185ba86b9a1b8a8b7a387b184819382739843b781b57184713270a897a3976197b18481939873b543b781847154719741863170319840b193b78381736173807375637653b64391439043754173417041643154314031) = box27679_4_gram79_run64 :=
  run_from_eq row27679Orientation.signs 32 59 0x7063765360727062763275a17681738170517541327086b981a7a18771a573856185a1756094705481937583985364539843b64354815081957185718471534150418621218085baa187b584b38475a38193984380435481a8718471a851854185ba86b9a1b8a8b7a387b184819382739843b781b57184713270a897a3976197b18481939873b543b781847154719741863170319840b193b78381736173807375637653b64391439043754173417041643154314031 box27679_4_gram79_run0_eq (run_from_eq row27679Orientation.signs 32 27 0x7063765360727062763275a17681738170517541327086b981a7a18771a573856185a1756094705481937583985364539843b64354815081957185718471534150418621218085baa187b584b38475a38193984380435481a8718471a851854185ba86b9a1b8a8b7a387b184819382739843b781b571 box27679_4_gram79_run32_eq (box27679_4_gram79_run64_eq))

def box27679_4_gram79 : Tree 12 := .close 91 0x7063765360727062763275a17681738170517541327086b981a7a18771a573856185a1756094705481937583985364539843b64354815081957185718471534150418621218085baa187b584b38475a38193984380435481a8718471a851854185ba86b9a1b8a8b7a387b184819382739843b781b57184713270a897a3976197b18481939873b543b781847154719741863170319840b193b78381736173807375637653b64391439043754173417041643154314031
private theorem box27679_4_gram79_checked : box27679_4_gram79.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram78_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram79_run (by decide +kernel)

private def box27679_4_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram78_right.bind (run row27679Orientation.signs 32 0xa35475a3a6537653a4535341a490a387a0875296a354a87195715471a84075a3a453a0515341a490a387a187a087a840a453a051a490a387a187a087a840a0515041a187a174a453547175a3a490a387a08784719270a897a397a0978193987397413270984080737563914390438043734170414031))).map Grid.toRows)
private def box27679_4_gram80_run0 : Option (Grid 12) := box27679_4_gram80_run0Rows.map Grid.ofRows
private theorem box27679_4_gram80_run0_eq : (box27679_4_gram78_right.bind (run row27679Orientation.signs 32 0xa35475a3a6537653a4535341a490a387a0875296a354a87195715471a84075a3a453a0515341a490a387a187a087a840a453a051a490a387a187a087a840a0515041a187a174a453547175a3a490a387a08784719270a897a397a0978193987397413270984080737563914390438043734170414031)) = box27679_4_gram80_run0 := by decide +kernel

private def box27679_4_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram80_run0.bind (run row27679Orientation.signs 27 0xa35475a3a6537653a4535341a490a387a0875296a354a87195715471a84075a3a453a0515341a490a387a187a087a840a453a051a490))).map Grid.toRows)
private def box27679_4_gram80_run32 : Option (Grid 12) := box27679_4_gram80_run32Rows.map Grid.ofRows
private theorem box27679_4_gram80_run32_eq : (box27679_4_gram80_run0.bind (run row27679Orientation.signs 27 0xa35475a3a6537653a4535341a490a387a0875296a354a87195715471a84075a3a453a0515341a490a387a187a087a840a453a051a490)) = box27679_4_gram80_run32 := by decide +kernel

private theorem box27679_4_gram80_run : box27679_4_gram78_right.bind (run row27679Orientation.signs 59 0xa35475a3a6537653a4535341a490a387a0875296a354a87195715471a84075a3a453a0515341a490a387a187a087a840a453a051a490a387a187a087a840a0515041a187a174a453547175a3a490a387a08784719270a897a397a0978193987397413270984080737563914390438043734170414031) = box27679_4_gram80_run32 :=
  run_from_eq row27679Orientation.signs 32 27 0xa35475a3a6537653a4535341a490a387a0875296a354a87195715471a84075a3a453a0515341a490a387a187a087a840a453a051a490a387a187a087a840a0515041a187a174a453547175a3a490a387a08784719270a897a397a0978193987397413270984080737563914390438043734170414031 box27679_4_gram80_run0_eq (box27679_4_gram80_run32_eq)

private def box27679_4_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram80_run32 0 0 1 7 (-85423544494894) false).map Grid.toRows)
private def box27679_4_gram80_left : Option (Grid 12) := box27679_4_gram80_leftRows.map Grid.ofRows
private theorem box27679_4_gram80_left_eq : splitChild? row27679Orientation.signs box27679_4_gram80_run32 0 0 1 7 (-85423544494894) false = box27679_4_gram80_left := by decide +kernel

private def box27679_4_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram80_run32 0 0 1 7 (-85423544494894) true).map Grid.toRows)
private def box27679_4_gram80_right : Option (Grid 12) := box27679_4_gram80_rightRows.map Grid.ofRows
private theorem box27679_4_gram80_right_eq : splitChild? row27679Orientation.signs box27679_4_gram80_run32 0 0 1 7 (-85423544494894) true = box27679_4_gram80_right := by decide +kernel

private def box27679_4_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram80_left.bind (run row27679Orientation.signs 13 0x40939072703192a69265a673527376329571974175417341a940))).map Grid.toRows)
private def box27679_4_gram81_run0 : Option (Grid 12) := box27679_4_gram81_run0Rows.map Grid.ofRows
private theorem box27679_4_gram81_run0_eq : (box27679_4_gram80_left.bind (run row27679Orientation.signs 13 0x40939072703192a69265a673527376329571974175417341a940)) = box27679_4_gram81_run0 := by decide +kernel

private theorem box27679_4_gram81_run : box27679_4_gram80_left.bind (run row27679Orientation.signs 13 0x40939072703192a69265a673527376329571974175417341a940) = box27679_4_gram81_run0 :=
  box27679_4_gram81_run0_eq

def box27679_4_gram81 : Tree 12 := .close 13 0x40939072703192a69265a673527376329571974175417341a940
private theorem box27679_4_gram81_checked : box27679_4_gram81.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram80_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram81_run (by decide +kernel)

private def box27679_4_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram80_right.bind (run row27679Orientation.signs 15 0x73a5a36575a3a67375637632a3713270a387a187a1757563763273417041))).map Grid.toRows)
private def box27679_4_gram82_run0 : Option (Grid 12) := box27679_4_gram82_run0Rows.map Grid.ofRows
private theorem box27679_4_gram82_run0_eq : (box27679_4_gram80_right.bind (run row27679Orientation.signs 15 0x73a5a36575a3a67375637632a3713270a387a187a1757563763273417041)) = box27679_4_gram82_run0 := by decide +kernel

private theorem box27679_4_gram82_run : box27679_4_gram80_right.bind (run row27679Orientation.signs 15 0x73a5a36575a3a67375637632a3713270a387a187a1757563763273417041) = box27679_4_gram82_run0 :=
  box27679_4_gram82_run0_eq

def box27679_4_gram82 : Tree 12 := .close 15 0x73a5a36575a3a67375637632a3713270a387a187a1757563763273417041
private theorem box27679_4_gram82_checked : box27679_4_gram82.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram80_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram82_run (by decide +kernel)

def box27679_4_gram80 : Tree 12 := .split 59 0xa35475a3a6537653a4535341a490a387a0875296a354a87195715471a84075a3a453a0515341a490a387a187a087a840a453a051a490a387a187a087a840a0515041a187a174a453547175a3a490a387a08784719270a897a397a0978193987397413270984080737563914390438043734170414031 1 7 (-85423544494894) box27679_4_gram81 box27679_4_gram82
private theorem box27679_4_gram80_checked : box27679_4_gram80.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram78_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram80_run box27679_4_gram80_left_eq box27679_4_gram80_right_eq box27679_4_gram81_checked box27679_4_gram82_checked

def box27679_4_gram78 : Tree 12 := .split 2 0x70317341 3 4 (134810322046235) box27679_4_gram79 box27679_4_gram80
private theorem box27679_4_gram78_checked : box27679_4_gram78.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram74_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram78_run box27679_4_gram78_left_eq box27679_4_gram78_right_eq box27679_4_gram79_checked box27679_4_gram80_checked

def box27679_4_gram74 : Tree 12 := .split 3 0x804354314031 1 7 (-90617283307739) box27679_4_gram75 box27679_4_gram78
private theorem box27679_4_gram74_checked : box27679_4_gram74.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram73_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram74_run box27679_4_gram74_left_eq box27679_4_gram74_right_eq box27679_4_gram75_checked box27679_4_gram78_checked

private def box27679_4_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram73_right.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_4_gram83_run0 : Option (Grid 12) := box27679_4_gram83_run0Rows.map Grid.ofRows
private theorem box27679_4_gram83_run0_eq : (box27679_4_gram73_right.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_4_gram83_run0 := by decide +kernel

private theorem box27679_4_gram83_run : box27679_4_gram73_right.bind (run row27679Orientation.signs 2 0x70317341) = box27679_4_gram83_run0 :=
  box27679_4_gram83_run0_eq

private def box27679_4_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram83_run0 0 0 1 7 (-90617283307739) false).map Grid.toRows)
private def box27679_4_gram83_left : Option (Grid 12) := box27679_4_gram83_leftRows.map Grid.ofRows
private theorem box27679_4_gram83_left_eq : splitChild? row27679Orientation.signs box27679_4_gram83_run0 0 0 1 7 (-90617283307739) false = box27679_4_gram83_left := by decide +kernel

private def box27679_4_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram83_run0 0 0 1 7 (-90617283307739) true).map Grid.toRows)
private def box27679_4_gram83_right : Option (Grid 12) := box27679_4_gram83_rightRows.map Grid.ofRows
private theorem box27679_4_gram83_right_eq : splitChild? row27679Orientation.signs box27679_4_gram83_run0 0 0 1 7 (-90617283307739) true = box27679_4_gram83_right := by decide +kernel

private def box27679_4_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram83_left.bind (run row27679Orientation.signs 2 0x76538271))).map Grid.toRows)
private def box27679_4_gram84_run0 : Option (Grid 12) := box27679_4_gram84_run0Rows.map Grid.ofRows
private theorem box27679_4_gram84_run0_eq : (box27679_4_gram83_left.bind (run row27679Orientation.signs 2 0x76538271)) = box27679_4_gram84_run0 := by decide +kernel

private theorem box27679_4_gram84_run : box27679_4_gram83_left.bind (run row27679Orientation.signs 2 0x76538271) = box27679_4_gram84_run0 :=
  box27679_4_gram84_run0_eq

private def box27679_4_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram84_run0 0 0 3 4 (155045962225361) false).map Grid.toRows)
private def box27679_4_gram84_left : Option (Grid 12) := box27679_4_gram84_leftRows.map Grid.ofRows
private theorem box27679_4_gram84_left_eq : splitChild? row27679Orientation.signs box27679_4_gram84_run0 0 0 3 4 (155045962225361) false = box27679_4_gram84_left := by decide +kernel

private def box27679_4_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram84_run0 0 0 3 4 (155045962225361) true).map Grid.toRows)
private def box27679_4_gram84_right : Option (Grid 12) := box27679_4_gram84_rightRows.map Grid.ofRows
private theorem box27679_4_gram84_right_eq : splitChild? row27679Orientation.signs box27679_4_gram84_run0 0 0 3 4 (155045962225361) true = box27679_4_gram84_right := by decide +kernel

private def box27679_4_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram84_left.bind (run row27679Orientation.signs 32 0x85a7a3875296a175a17475a35273a453957154715431a821a387a175a17475a353415431a821a387a175a45375325471a8215296a175a174a45375329571529675a3527395715341547175a3a387a821a132a3879270a897a3978273217375637632987197413270974091408173914390437341704154314031))).map Grid.toRows)
private def box27679_4_gram85_run0 : Option (Grid 12) := box27679_4_gram85_run0Rows.map Grid.ofRows
private theorem box27679_4_gram85_run0_eq : (box27679_4_gram84_left.bind (run row27679Orientation.signs 32 0x85a7a3875296a175a17475a35273a453957154715431a821a387a175a17475a353415431a821a387a175a45375325471a8215296a175a174a45375329571529675a3527395715341547175a3a387a821a132a3879270a897a3978273217375637632987197413270974091408173914390437341704154314031)) = box27679_4_gram85_run0 := by decide +kernel

private def box27679_4_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram85_run0.bind (run row27679Orientation.signs 29 0x85a7a3875296a175a17475a35273a453957154715431a821a387a175a17475a353415431a821a387a175a45375325471a8215296a175a174a453))).map Grid.toRows)
private def box27679_4_gram85_run32 : Option (Grid 12) := box27679_4_gram85_run32Rows.map Grid.ofRows
private theorem box27679_4_gram85_run32_eq : (box27679_4_gram85_run0.bind (run row27679Orientation.signs 29 0x85a7a3875296a175a17475a35273a453957154715431a821a387a175a17475a353415431a821a387a175a45375325471a8215296a175a174a453)) = box27679_4_gram85_run32 := by decide +kernel

private theorem box27679_4_gram85_run : box27679_4_gram84_left.bind (run row27679Orientation.signs 61 0x85a7a3875296a175a17475a35273a453957154715431a821a387a175a17475a353415431a821a387a175a45375325471a8215296a175a174a45375329571529675a3527395715341547175a3a387a821a132a3879270a897a3978273217375637632987197413270974091408173914390437341704154314031) = box27679_4_gram85_run32 :=
  run_from_eq row27679Orientation.signs 32 29 0x85a7a3875296a175a17475a35273a453957154715431a821a387a175a17475a353415431a821a387a175a45375325471a8215296a175a174a45375329571529675a3527395715341547175a3a387a821a132a3879270a897a3978273217375637632987197413270974091408173914390437341704154314031 box27679_4_gram85_run0_eq (box27679_4_gram85_run32_eq)

private def box27679_4_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram85_run32 0 0 1 7 (-95811022120584) false).map Grid.toRows)
private def box27679_4_gram85_left : Option (Grid 12) := box27679_4_gram85_leftRows.map Grid.ofRows
private theorem box27679_4_gram85_left_eq : splitChild? row27679Orientation.signs box27679_4_gram85_run32 0 0 1 7 (-95811022120584) false = box27679_4_gram85_left := by decide +kernel

private def box27679_4_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram85_run32 0 0 1 7 (-95811022120584) true).map Grid.toRows)
private def box27679_4_gram85_right : Option (Grid 12) := box27679_4_gram85_rightRows.map Grid.ofRows
private theorem box27679_4_gram85_right_eq : splitChild? row27679Orientation.signs box27679_4_gram85_run32 0 0 1 7 (-95811022120584) true = box27679_4_gram85_right := by decide +kernel

private def box27679_4_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram85_left.bind (run row27679Orientation.signs 29 0xa26552a3a673a273a653a3527632a371a3413270a387a1875296a175a85475a38173a453753295718571a471847154719741734153417031a821))).map Grid.toRows)
private def box27679_4_gram86_run0 : Option (Grid 12) := box27679_4_gram86_run0Rows.map Grid.ofRows
private theorem box27679_4_gram86_run0_eq : (box27679_4_gram85_left.bind (run row27679Orientation.signs 29 0xa26552a3a673a273a653a3527632a371a3413270a387a1875296a175a85475a38173a453753295718571a471847154719741734153417031a821)) = box27679_4_gram86_run0 := by decide +kernel

private theorem box27679_4_gram86_run : box27679_4_gram85_left.bind (run row27679Orientation.signs 29 0xa26552a3a673a273a653a3527632a371a3413270a387a1875296a175a85475a38173a453753295718571a471847154719741734153417031a821) = box27679_4_gram86_run0 :=
  box27679_4_gram86_run0_eq

def box27679_4_gram86 : Tree 12 := .close 29 0xa26552a3a673a273a653a3527632a371a3413270a387a1875296a175a85475a38173a453753295718571a471847154719741734153417031a821
private theorem box27679_4_gram86_checked : box27679_4_gram86.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram85_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram86_run (by decide +kernel)

private def box27679_4_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram85_right.bind (run row27679Orientation.signs 25 0x716575a3a3527632a3713270a3976197a387a1875296a895a17575a3a9739873857381737632987195718571974173417041))).map Grid.toRows)
private def box27679_4_gram87_run0 : Option (Grid 12) := box27679_4_gram87_run0Rows.map Grid.ofRows
private theorem box27679_4_gram87_run0_eq : (box27679_4_gram85_right.bind (run row27679Orientation.signs 25 0x716575a3a3527632a3713270a3976197a387a1875296a895a17575a3a9739873857381737632987195718571974173417041)) = box27679_4_gram87_run0 := by decide +kernel

private theorem box27679_4_gram87_run : box27679_4_gram85_right.bind (run row27679Orientation.signs 25 0x716575a3a3527632a3713270a3976197a387a1875296a895a17575a3a9739873857381737632987195718571974173417041) = box27679_4_gram87_run0 :=
  box27679_4_gram87_run0_eq

def box27679_4_gram87 : Tree 12 := .close 25 0x716575a3a3527632a3713270a3976197a387a1875296a895a17575a3a9739873857381737632987195718571974173417041
private theorem box27679_4_gram87_checked : box27679_4_gram87.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram85_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram87_run (by decide +kernel)

def box27679_4_gram85 : Tree 12 := .split 61 0x85a7a3875296a175a17475a35273a453957154715431a821a387a175a17475a353415431a821a387a175a45375325471a8215296a175a174a45375329571529675a3527395715341547175a3a387a821a132a3879270a897a3978273217375637632987197413270974091408173914390437341704154314031 1 7 (-95811022120584) box27679_4_gram86 box27679_4_gram87
private theorem box27679_4_gram85_checked : box27679_4_gram85.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram84_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram85_run box27679_4_gram85_left_eq box27679_4_gram85_right_eq box27679_4_gram86_checked box27679_4_gram87_checked

private def box27679_4_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram84_right.bind (run row27679Orientation.signs 9 0xa89798719741974091409143904370414031))).map Grid.toRows)
private def box27679_4_gram88_run0 : Option (Grid 12) := box27679_4_gram88_run0Rows.map Grid.ofRows
private theorem box27679_4_gram88_run0_eq : (box27679_4_gram84_right.bind (run row27679Orientation.signs 9 0xa89798719741974091409143904370414031)) = box27679_4_gram88_run0 := by decide +kernel

private theorem box27679_4_gram88_run : box27679_4_gram84_right.bind (run row27679Orientation.signs 9 0xa89798719741974091409143904370414031) = box27679_4_gram88_run0 :=
  box27679_4_gram88_run0_eq

private def box27679_4_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram88_run0 0 0 1 7 (-95811022120584) false).map Grid.toRows)
private def box27679_4_gram88_left : Option (Grid 12) := box27679_4_gram88_leftRows.map Grid.ofRows
private theorem box27679_4_gram88_left_eq : splitChild? row27679Orientation.signs box27679_4_gram88_run0 0 0 1 7 (-95811022120584) false = box27679_4_gram88_left := by decide +kernel

private def box27679_4_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram88_run0 0 0 1 7 (-95811022120584) true).map Grid.toRows)
private def box27679_4_gram88_right : Option (Grid 12) := box27679_4_gram88_rightRows.map Grid.ofRows
private theorem box27679_4_gram88_right_eq : splitChild? row27679Orientation.signs box27679_4_gram88_run0 0 0 1 7 (-95811022120584) true = box27679_4_gram88_right := by decide +kernel

private def box27679_4_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram88_left.bind (run row27679Orientation.signs 22 0x716575a37632a371a32163976197a387a17575a321737563763232709740a897a397a3879871974173417041))).map Grid.toRows)
private def box27679_4_gram89_run0 : Option (Grid 12) := box27679_4_gram89_run0Rows.map Grid.ofRows
private theorem box27679_4_gram89_run0_eq : (box27679_4_gram88_left.bind (run row27679Orientation.signs 22 0x716575a37632a371a32163976197a387a17575a321737563763232709740a897a397a3879871974173417041)) = box27679_4_gram89_run0 := by decide +kernel

private theorem box27679_4_gram89_run : box27679_4_gram88_left.bind (run row27679Orientation.signs 22 0x716575a37632a371a32163976197a387a17575a321737563763232709740a897a397a3879871974173417041) = box27679_4_gram89_run0 :=
  box27679_4_gram89_run0_eq

def box27679_4_gram89 : Tree 12 := .close 22 0x716575a37632a371a32163976197a387a17575a321737563763232709740a897a397a3879871974173417041
private theorem box27679_4_gram89_checked : box27679_4_gram89.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram88_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram89_run (by decide +kernel)

private def box27679_4_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram88_right.bind (run row27679Orientation.signs 17 0x716575a36197a387a375a36575a3a673756376323270a897a397a387974173417041))).map Grid.toRows)
private def box27679_4_gram90_run0 : Option (Grid 12) := box27679_4_gram90_run0Rows.map Grid.ofRows
private theorem box27679_4_gram90_run0_eq : (box27679_4_gram88_right.bind (run row27679Orientation.signs 17 0x716575a36197a387a375a36575a3a673756376323270a897a397a387974173417041)) = box27679_4_gram90_run0 := by decide +kernel

private theorem box27679_4_gram90_run : box27679_4_gram88_right.bind (run row27679Orientation.signs 17 0x716575a36197a387a375a36575a3a673756376323270a897a397a387974173417041) = box27679_4_gram90_run0 :=
  box27679_4_gram90_run0_eq

def box27679_4_gram90 : Tree 12 := .close 17 0x716575a36197a387a375a36575a3a673756376323270a897a397a387974173417041
private theorem box27679_4_gram90_checked : box27679_4_gram90.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram88_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram90_run (by decide +kernel)

def box27679_4_gram88 : Tree 12 := .split 9 0xa89798719741974091409143904370414031 1 7 (-95811022120584) box27679_4_gram89 box27679_4_gram90
private theorem box27679_4_gram88_checked : box27679_4_gram88.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram84_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram88_run box27679_4_gram88_left_eq box27679_4_gram88_right_eq box27679_4_gram89_checked box27679_4_gram90_checked

def box27679_4_gram84 : Tree 12 := .split 2 0x76538271 3 4 (155045962225361) box27679_4_gram85 box27679_4_gram88
private theorem box27679_4_gram84_checked : box27679_4_gram84.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram83_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram84_run box27679_4_gram84_left_eq box27679_4_gram84_right_eq box27679_4_gram85_checked box27679_4_gram88_checked

private theorem box27679_4_gram91_run : box27679_4_gram83_right.bind (run row27679Orientation.signs 0 0x0) = box27679_4_gram83_right :=
  run_from_zero row27679Orientation.signs 0 box27679_4_gram83_right

private def box27679_4_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram83_right 0 0 3 4 (155045962225361) false).map Grid.toRows)
private def box27679_4_gram91_left : Option (Grid 12) := box27679_4_gram91_leftRows.map Grid.ofRows
private theorem box27679_4_gram91_left_eq : splitChild? row27679Orientation.signs box27679_4_gram83_right 0 0 3 4 (155045962225361) false = box27679_4_gram91_left := by decide +kernel

private def box27679_4_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram83_right 0 0 3 4 (155045962225361) true).map Grid.toRows)
private def box27679_4_gram91_right : Option (Grid 12) := box27679_4_gram91_rightRows.map Grid.ofRows
private theorem box27679_4_gram91_right_eq : splitChild? row27679Orientation.signs box27679_4_gram83_right 0 0 3 4 (155045962225361) true = box27679_4_gram91_right := by decide +kernel

private def box27679_4_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram91_left.bind (run row27679Orientation.signs 14 0xa387a897a39797413270984091408073914390438043734170414031))).map Grid.toRows)
private def box27679_4_gram92_run0 : Option (Grid 12) := box27679_4_gram92_run0Rows.map Grid.ofRows
private theorem box27679_4_gram92_run0_eq : (box27679_4_gram91_left.bind (run row27679Orientation.signs 14 0xa387a897a39797413270984091408073914390438043734170414031)) = box27679_4_gram92_run0 := by decide +kernel

private theorem box27679_4_gram92_run : box27679_4_gram91_left.bind (run row27679Orientation.signs 14 0xa387a897a39797413270984091408073914390438043734170414031) = box27679_4_gram92_run0 :=
  box27679_4_gram92_run0_eq

private def box27679_4_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram92_run0 0 0 1 7 (-85423544494894) false).map Grid.toRows)
private def box27679_4_gram92_left : Option (Grid 12) := box27679_4_gram92_leftRows.map Grid.ofRows
private theorem box27679_4_gram92_left_eq : splitChild? row27679Orientation.signs box27679_4_gram92_run0 0 0 1 7 (-85423544494894) false = box27679_4_gram92_left := by decide +kernel

private def box27679_4_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram92_run0 0 0 1 7 (-85423544494894) true).map Grid.toRows)
private def box27679_4_gram92_right : Option (Grid 12) := box27679_4_gram92_rightRows.map Grid.ofRows
private theorem box27679_4_gram92_right_eq : splitChild? row27679Orientation.signs box27679_4_gram92_run0 0 0 1 7 (-85423544494894) true = box27679_4_gram92_right := by decide +kernel

private def box27679_4_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram92_left.bind (run row27679Orientation.signs 21 0x51a7a1877596a17575a3756376329571a821a3213270a17575a382738173217375637632974173417041))).map Grid.toRows)
private def box27679_4_gram93_run0 : Option (Grid 12) := box27679_4_gram93_run0Rows.map Grid.ofRows
private theorem box27679_4_gram93_run0_eq : (box27679_4_gram92_left.bind (run row27679Orientation.signs 21 0x51a7a1877596a17575a3756376329571a821a3213270a17575a382738173217375637632974173417041)) = box27679_4_gram93_run0 := by decide +kernel

private theorem box27679_4_gram93_run : box27679_4_gram92_left.bind (run row27679Orientation.signs 21 0x51a7a1877596a17575a3756376329571a821a3213270a17575a382738173217375637632974173417041) = box27679_4_gram93_run0 :=
  box27679_4_gram93_run0_eq

def box27679_4_gram93 : Tree 12 := .close 21 0x51a7a1877596a17575a3756376329571a821a3213270a17575a382738173217375637632974173417041
private theorem box27679_4_gram93_checked : box27679_4_gram93.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram92_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram93_run (by decide +kernel)

private def box27679_4_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram92_right.bind (run row27679Orientation.signs 31 0x51a7a1877596a175a85475a385737563a45376329571857184715471a490327085a7a897a397a097a387a08775a381738073756376329871974173417041))).map Grid.toRows)
private def box27679_4_gram94_run0 : Option (Grid 12) := box27679_4_gram94_run0Rows.map Grid.ofRows
private theorem box27679_4_gram94_run0_eq : (box27679_4_gram92_right.bind (run row27679Orientation.signs 31 0x51a7a1877596a175a85475a385737563a45376329571857184715471a490327085a7a897a397a097a387a08775a381738073756376329871974173417041)) = box27679_4_gram94_run0 := by decide +kernel

private theorem box27679_4_gram94_run : box27679_4_gram92_right.bind (run row27679Orientation.signs 31 0x51a7a1877596a175a85475a385737563a45376329571857184715471a490327085a7a897a397a097a387a08775a381738073756376329871974173417041) = box27679_4_gram94_run0 :=
  box27679_4_gram94_run0_eq

def box27679_4_gram94 : Tree 12 := .close 31 0x51a7a1877596a175a85475a385737563a45376329571857184715471a490327085a7a897a397a097a387a08775a381738073756376329871974173417041
private theorem box27679_4_gram94_checked : box27679_4_gram94.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram92_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram94_run (by decide +kernel)

def box27679_4_gram92 : Tree 12 := .split 14 0xa387a897a39797413270984091408073914390438043734170414031 1 7 (-85423544494894) box27679_4_gram93 box27679_4_gram94
private theorem box27679_4_gram92_checked : box27679_4_gram92.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram91_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram92_run box27679_4_gram92_left_eq box27679_4_gram92_right_eq box27679_4_gram93_checked box27679_4_gram94_checked

private def box27679_4_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram91_right.bind (run row27679Orientation.signs 15 0xa387a897a397619775637632987197413270914091439043734170414031))).map Grid.toRows)
private def box27679_4_gram95_run0 : Option (Grid 12) := box27679_4_gram95_run0Rows.map Grid.ofRows
private theorem box27679_4_gram95_run0_eq : (box27679_4_gram91_right.bind (run row27679Orientation.signs 15 0xa387a897a397619775637632987197413270914091439043734170414031)) = box27679_4_gram95_run0 := by decide +kernel

private theorem box27679_4_gram95_run : box27679_4_gram91_right.bind (run row27679Orientation.signs 15 0xa387a897a397619775637632987197413270914091439043734170414031) = box27679_4_gram95_run0 :=
  box27679_4_gram95_run0_eq

private def box27679_4_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram95_run0 0 0 1 7 (-85423544494894) false).map Grid.toRows)
private def box27679_4_gram95_left : Option (Grid 12) := box27679_4_gram95_leftRows.map Grid.ofRows
private theorem box27679_4_gram95_left_eq : splitChild? row27679Orientation.signs box27679_4_gram95_run0 0 0 1 7 (-85423544494894) false = box27679_4_gram95_left := by decide +kernel

private def box27679_4_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram95_run0 0 0 1 7 (-85423544494894) true).map Grid.toRows)
private def box27679_4_gram95_right : Option (Grid 12) := box27679_4_gram95_rightRows.map Grid.ofRows
private theorem box27679_4_gram95_right_eq : splitChild? row27679Orientation.signs box27679_4_gram95_run0 0 0 1 7 (-85423544494894) true = box27679_4_gram95_right := by decide +kernel

private def box27679_4_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram95_left.bind (run row27679Orientation.signs 29 0x76327651635175415341543153a76197a387a3756175a36575a3a673756376325471a8213270a397a387a165a673827381732173974173417041))).map Grid.toRows)
private def box27679_4_gram96_run0 : Option (Grid 12) := box27679_4_gram96_run0Rows.map Grid.ofRows
private theorem box27679_4_gram96_run0_eq : (box27679_4_gram95_left.bind (run row27679Orientation.signs 29 0x76327651635175415341543153a76197a387a3756175a36575a3a673756376325471a8213270a397a387a165a673827381732173974173417041)) = box27679_4_gram96_run0 := by decide +kernel

private theorem box27679_4_gram96_run : box27679_4_gram95_left.bind (run row27679Orientation.signs 29 0x76327651635175415341543153a76197a387a3756175a36575a3a673756376325471a8213270a397a387a165a673827381732173974173417041) = box27679_4_gram96_run0 :=
  box27679_4_gram96_run0_eq

def box27679_4_gram96 : Tree 12 := .close 29 0x76327651635175415341543153a76197a387a3756175a36575a3a673756376325471a8213270a397a387a165a673827381732173974173417041
private theorem box27679_4_gram96_checked : box27679_4_gram96.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram95_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram96_run (by decide +kernel)

private def box27679_4_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram95_right.bind (run row27679Orientation.signs 22 0x753153a7a387a375a36575a3a673756376325341a8213270a397a387a165a673827321737632547173417041))).map Grid.toRows)
private def box27679_4_gram97_run0 : Option (Grid 12) := box27679_4_gram97_run0Rows.map Grid.ofRows
private theorem box27679_4_gram97_run0_eq : (box27679_4_gram95_right.bind (run row27679Orientation.signs 22 0x753153a7a387a375a36575a3a673756376325341a8213270a397a387a165a673827321737632547173417041)) = box27679_4_gram97_run0 := by decide +kernel

private theorem box27679_4_gram97_run : box27679_4_gram95_right.bind (run row27679Orientation.signs 22 0x753153a7a387a375a36575a3a673756376325341a8213270a397a387a165a673827321737632547173417041) = box27679_4_gram97_run0 :=
  box27679_4_gram97_run0_eq

def box27679_4_gram97 : Tree 12 := .close 22 0x753153a7a387a375a36575a3a673756376325341a8213270a397a387a165a673827321737632547173417041
private theorem box27679_4_gram97_checked : box27679_4_gram97.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram95_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram97_run (by decide +kernel)

def box27679_4_gram95 : Tree 12 := .split 15 0xa387a897a397619775637632987197413270914091439043734170414031 1 7 (-85423544494894) box27679_4_gram96 box27679_4_gram97
private theorem box27679_4_gram95_checked : box27679_4_gram95.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram91_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram95_run box27679_4_gram95_left_eq box27679_4_gram95_right_eq box27679_4_gram96_checked box27679_4_gram97_checked

def box27679_4_gram91 : Tree 12 := .split 0 0x0 3 4 (155045962225361) box27679_4_gram92 box27679_4_gram95
private theorem box27679_4_gram91_checked : box27679_4_gram91.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram83_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram91_run box27679_4_gram91_left_eq box27679_4_gram91_right_eq box27679_4_gram92_checked box27679_4_gram95_checked

def box27679_4_gram83 : Tree 12 := .split 2 0x70317341 1 7 (-90617283307739) box27679_4_gram84 box27679_4_gram91
private theorem box27679_4_gram83_checked : box27679_4_gram83.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram73_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram83_run box27679_4_gram83_left_eq box27679_4_gram83_right_eq box27679_4_gram84_checked box27679_4_gram91_checked

def box27679_4_gram73 : Tree 12 := .split 1 0x8271 3 4 (144928142135798) box27679_4_gram74 box27679_4_gram83
theorem box27679_4_gram73_checked : box27679_4_gram73.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram72_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram73_run box27679_4_gram73_left_eq box27679_4_gram73_right_eq box27679_4_gram74_checked box27679_4_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
