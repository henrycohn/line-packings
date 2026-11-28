module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram1843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1795_right.bind (run row17503Orientation.signs 8 0x51a491a454a1a941519891a451a454a1a94191a8519851a4a341a031))).map Grid.toRows)
private def box17503_11_gram1843_run0 : Option (Grid 11) := box17503_11_gram1843_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1843_run0_eq : (box17503_11_gram1795_right.bind (run row17503Orientation.signs 8 0x51a491a454a1a941519891a451a454a1a94191a8519851a4a341a031)) = box17503_11_gram1843_run0 := by decide +kernel

private def box17503_11_gram1843_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1843_run0.bind (run row17503Orientation.signs 6 0x51a491a454a1a941519891a4))).map Grid.toRows)
private def box17503_11_gram1843_run8 : Option (Grid 11) := box17503_11_gram1843_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1843_run8_eq : (box17503_11_gram1843_run0.bind (run row17503Orientation.signs 6 0x51a491a454a1a941519891a4)) = box17503_11_gram1843_run8 := by decide +kernel

private theorem box17503_11_gram1843_run : box17503_11_gram1795_right.bind (run row17503Orientation.signs 14 0x51a491a454a1a941519891a451a454a1a94191a8519851a4a341a031) = box17503_11_gram1843_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x51a491a454a1a941519891a451a454a1a94191a8519851a4a341a031 box17503_11_gram1843_run0_eq (box17503_11_gram1843_run8_eq)

private def box17503_11_gram1843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1843_run8 0 0 8 10 (-74612961007905) false).map Grid.toRows)
private def box17503_11_gram1843_left : Option (Grid 11) := box17503_11_gram1843_leftRows.map Grid.ofRows
private theorem box17503_11_gram1843_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1843_run8 0 0 8 10 (-74612961007905) false = box17503_11_gram1843_left := by decide +kernel

private def box17503_11_gram1843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1843_run8 0 0 8 10 (-74612961007905) true).map Grid.toRows)
private def box17503_11_gram1843_right : Option (Grid 11) := box17503_11_gram1843_rightRows.map Grid.ofRows
private theorem box17503_11_gram1843_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1843_run8 0 0 8 10 (-74612961007905) true = box17503_11_gram1843_right := by decide +kernel

private def box17503_11_gram1844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1843_left.bind (run row17503Orientation.signs 8 0x428082404230842042968295329595a392a384a140a1a39143919381a2514251a941a03180316480215081a953a850a8a198519886a7a69791a451a454a381a3605297a184a140a1849143919381a941a031a31053a891a850a8a38791a4a18387a150a1a981a081))).map Grid.toRows)
private def box17503_11_gram1844_run0 : Option (Grid 11) := box17503_11_gram1844_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1844_run0_eq : (box17503_11_gram1843_left.bind (run row17503Orientation.signs 8 0x428082404230842042968295329595a392a384a140a1a39143919381a2514251a941a03180316480215081a953a850a8a198519886a7a69791a451a454a381a3605297a184a140a1849143919381a941a031a31053a891a850a8a38791a4a18387a150a1a981a081)) = box17503_11_gram1844_run0 := by decide +kernel

private def box17503_11_gram1844_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1844_run0.bind (run row17503Orientation.signs 8 0x428082404230842042968295329595a392a384a140a1a39143919381a2514251a941a03180316480215081a953a850a8a198519886a7a69791a451a454a381a3605297a184a140a1849143919381a941a031a31053a891a8))).map Grid.toRows)
private def box17503_11_gram1844_run8 : Option (Grid 11) := box17503_11_gram1844_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1844_run8_eq : (box17503_11_gram1844_run0.bind (run row17503Orientation.signs 8 0x428082404230842042968295329595a392a384a140a1a39143919381a2514251a941a03180316480215081a953a850a8a198519886a7a69791a451a454a381a3605297a184a140a1849143919381a941a031a31053a891a8)) = box17503_11_gram1844_run8 := by decide +kernel

private def box17503_11_gram1844_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1844_run8.bind (run row17503Orientation.signs 8 0x428082404230842042968295329595a392a384a140a1a39143919381a2514251a941a03180316480215081a953a850a8a198519886a7a69791a451a454a381a3605297a184a140a1))).map Grid.toRows)
private def box17503_11_gram1844_run16 : Option (Grid 11) := box17503_11_gram1844_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1844_run16_eq : (box17503_11_gram1844_run8.bind (run row17503Orientation.signs 8 0x428082404230842042968295329595a392a384a140a1a39143919381a2514251a941a03180316480215081a953a850a8a198519886a7a69791a451a454a381a3605297a184a140a1)) = box17503_11_gram1844_run16 := by decide +kernel

private def box17503_11_gram1844_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1844_run16.bind (run row17503Orientation.signs 8 0x428082404230842042968295329595a392a384a140a1a39143919381a2514251a941a03180316480215081a953a850a8a198519886a7a697))).map Grid.toRows)
private def box17503_11_gram1844_run24 : Option (Grid 11) := box17503_11_gram1844_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1844_run24_eq : (box17503_11_gram1844_run16.bind (run row17503Orientation.signs 8 0x428082404230842042968295329595a392a384a140a1a39143919381a2514251a941a03180316480215081a953a850a8a198519886a7a697)) = box17503_11_gram1844_run24 := by decide +kernel

private def box17503_11_gram1844_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1844_run24.bind (run row17503Orientation.signs 8 0x428082404230842042968295329595a392a384a140a1a39143919381a2514251a941a03180316480))).map Grid.toRows)
private def box17503_11_gram1844_run32 : Option (Grid 11) := box17503_11_gram1844_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1844_run32_eq : (box17503_11_gram1844_run24.bind (run row17503Orientation.signs 8 0x428082404230842042968295329595a392a384a140a1a39143919381a2514251a941a03180316480)) = box17503_11_gram1844_run32 := by decide +kernel

private def box17503_11_gram1844_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1844_run32.bind (run row17503Orientation.signs 8 0x428082404230842042968295329595a392a384a140a1a391))).map Grid.toRows)
private def box17503_11_gram1844_run40 : Option (Grid 11) := box17503_11_gram1844_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1844_run40_eq : (box17503_11_gram1844_run32.bind (run row17503Orientation.signs 8 0x428082404230842042968295329595a392a384a140a1a391)) = box17503_11_gram1844_run40 := by decide +kernel

private def box17503_11_gram1844_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1844_run40.bind (run row17503Orientation.signs 4 0x4280824042308420))).map Grid.toRows)
private def box17503_11_gram1844_run48 : Option (Grid 11) := box17503_11_gram1844_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1844_run48_eq : (box17503_11_gram1844_run40.bind (run row17503Orientation.signs 4 0x4280824042308420)) = box17503_11_gram1844_run48 := by decide +kernel

private theorem box17503_11_gram1844_run : box17503_11_gram1843_left.bind (run row17503Orientation.signs 52 0x428082404230842042968295329595a392a384a140a1a39143919381a2514251a941a03180316480215081a953a850a8a198519886a7a69791a451a454a381a3605297a184a140a1849143919381a941a031a31053a891a850a8a38791a4a18387a150a1a981a081) = box17503_11_gram1844_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x428082404230842042968295329595a392a384a140a1a39143919381a2514251a941a03180316480215081a953a850a8a198519886a7a69791a451a454a381a3605297a184a140a1849143919381a941a031a31053a891a850a8a38791a4a18387a150a1a981a081 box17503_11_gram1844_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x428082404230842042968295329595a392a384a140a1a39143919381a2514251a941a03180316480215081a953a850a8a198519886a7a69791a451a454a381a3605297a184a140a1849143919381a941a031a31053a891a8 box17503_11_gram1844_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x428082404230842042968295329595a392a384a140a1a39143919381a2514251a941a03180316480215081a953a850a8a198519886a7a69791a451a454a381a3605297a184a140a1 box17503_11_gram1844_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x428082404230842042968295329595a392a384a140a1a39143919381a2514251a941a03180316480215081a953a850a8a198519886a7a697 box17503_11_gram1844_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x428082404230842042968295329595a392a384a140a1a39143919381a2514251a941a03180316480 box17503_11_gram1844_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x428082404230842042968295329595a392a384a140a1a391 box17503_11_gram1844_run40_eq (box17503_11_gram1844_run48_eq))))))

def box17503_11_gram1844 : Tree 11 := .close 52 0x428082404230842042968295329595a392a384a140a1a39143919381a2514251a941a03180316480215081a953a850a8a198519886a7a69791a451a454a381a3605297a184a140a1849143919381a941a031a31053a891a850a8a38791a4a18387a150a1a981a081
private theorem box17503_11_gram1844_checked : box17503_11_gram1844.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1843_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1844_run (by decide +kernel)

private theorem box17503_11_gram1845_run : box17503_11_gram1843_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1843_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1843_right

private def box17503_11_gram1845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1843_right 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram1845_left : Option (Grid 11) := box17503_11_gram1845_leftRows.map Grid.ofRows
private theorem box17503_11_gram1845_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1843_right 0 0 1 8 (175158244879040) false = box17503_11_gram1845_left := by decide +kernel

private def box17503_11_gram1845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1843_right 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram1845_right : Option (Grid 11) := box17503_11_gram1845_rightRows.map Grid.ofRows
private theorem box17503_11_gram1845_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1843_right 0 0 1 8 (175158244879040) true = box17503_11_gram1845_right := by decide +kernel

private def box17503_11_gram1846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1845_left.bind (run row17503Orientation.signs 8 0x93a853a891a4a371a94191a4a1837183a371a941503153a887a3a183a3715198718387a184918031))).map Grid.toRows)
private def box17503_11_gram1846_run0 : Option (Grid 11) := box17503_11_gram1846_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1846_run0_eq : (box17503_11_gram1845_left.bind (run row17503Orientation.signs 8 0x93a853a891a4a371a94191a4a1837183a371a941503153a887a3a183a3715198718387a184918031)) = box17503_11_gram1846_run0 := by decide +kernel

private def box17503_11_gram1846_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1846_run0.bind (run row17503Orientation.signs 8 0x93a853a891a4a371a94191a4a1837183a371a941503153a8))).map Grid.toRows)
private def box17503_11_gram1846_run8 : Option (Grid 11) := box17503_11_gram1846_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1846_run8_eq : (box17503_11_gram1846_run0.bind (run row17503Orientation.signs 8 0x93a853a891a4a371a94191a4a1837183a371a941503153a8)) = box17503_11_gram1846_run8 := by decide +kernel

private def box17503_11_gram1846_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1846_run8.bind (run row17503Orientation.signs 4 0x93a853a891a4a371))).map Grid.toRows)
private def box17503_11_gram1846_run16 : Option (Grid 11) := box17503_11_gram1846_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1846_run16_eq : (box17503_11_gram1846_run8.bind (run row17503Orientation.signs 4 0x93a853a891a4a371)) = box17503_11_gram1846_run16 := by decide +kernel

private theorem box17503_11_gram1846_run : box17503_11_gram1845_left.bind (run row17503Orientation.signs 20 0x93a853a891a4a371a94191a4a1837183a371a941503153a887a3a183a3715198718387a184918031) = box17503_11_gram1846_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x93a853a891a4a371a94191a4a1837183a371a941503153a887a3a183a3715198718387a184918031 box17503_11_gram1846_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x93a853a891a4a371a94191a4a1837183a371a941503153a8 box17503_11_gram1846_run8_eq (box17503_11_gram1846_run16_eq))

private def box17503_11_gram1846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1846_run16 0 0 8 10 (-62136645636466) false).map Grid.toRows)
private def box17503_11_gram1846_left : Option (Grid 11) := box17503_11_gram1846_leftRows.map Grid.ofRows
private theorem box17503_11_gram1846_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1846_run16 0 0 8 10 (-62136645636466) false = box17503_11_gram1846_left := by decide +kernel

private def box17503_11_gram1846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1846_run16 0 0 8 10 (-62136645636466) true).map Grid.toRows)
private def box17503_11_gram1846_right : Option (Grid 11) := box17503_11_gram1846_rightRows.map Grid.ofRows
private theorem box17503_11_gram1846_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1846_run16 0 0 8 10 (-62136645636466) true = box17503_11_gram1846_right := by decide +kernel

private def box17503_11_gram1847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1846_left.bind (run row17503Orientation.signs 8 0x90525042429654a39271435172514251903164802150a31097a895a875a893a853a850a891a4605284a154a140a1a941a031a31091a851a850a886a751a495a3a18387a154a1a081))).map Grid.toRows)
private def box17503_11_gram1847_run0 : Option (Grid 11) := box17503_11_gram1847_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1847_run0_eq : (box17503_11_gram1846_left.bind (run row17503Orientation.signs 8 0x90525042429654a39271435172514251903164802150a31097a895a875a893a853a850a891a4605284a154a140a1a941a031a31091a851a850a886a751a495a3a18387a154a1a081)) = box17503_11_gram1847_run0 := by decide +kernel

private def box17503_11_gram1847_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1847_run0.bind (run row17503Orientation.signs 8 0x90525042429654a39271435172514251903164802150a31097a895a875a893a853a850a891a4605284a154a140a1a941a031a31091a851a8))).map Grid.toRows)
private def box17503_11_gram1847_run8 : Option (Grid 11) := box17503_11_gram1847_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1847_run8_eq : (box17503_11_gram1847_run0.bind (run row17503Orientation.signs 8 0x90525042429654a39271435172514251903164802150a31097a895a875a893a853a850a891a4605284a154a140a1a941a031a31091a851a8)) = box17503_11_gram1847_run8 := by decide +kernel

private def box17503_11_gram1847_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1847_run8.bind (run row17503Orientation.signs 8 0x90525042429654a39271435172514251903164802150a31097a895a875a893a853a850a891a46052))).map Grid.toRows)
private def box17503_11_gram1847_run16 : Option (Grid 11) := box17503_11_gram1847_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1847_run16_eq : (box17503_11_gram1847_run8.bind (run row17503Orientation.signs 8 0x90525042429654a39271435172514251903164802150a31097a895a875a893a853a850a891a46052)) = box17503_11_gram1847_run16 := by decide +kernel

private def box17503_11_gram1847_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1847_run16.bind (run row17503Orientation.signs 8 0x90525042429654a39271435172514251903164802150a310))).map Grid.toRows)
private def box17503_11_gram1847_run24 : Option (Grid 11) := box17503_11_gram1847_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1847_run24_eq : (box17503_11_gram1847_run16.bind (run row17503Orientation.signs 8 0x90525042429654a39271435172514251903164802150a310)) = box17503_11_gram1847_run24 := by decide +kernel

private def box17503_11_gram1847_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1847_run24.bind (run row17503Orientation.signs 4 0x90525042429654a3))).map Grid.toRows)
private def box17503_11_gram1847_run32 : Option (Grid 11) := box17503_11_gram1847_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1847_run32_eq : (box17503_11_gram1847_run24.bind (run row17503Orientation.signs 4 0x90525042429654a3)) = box17503_11_gram1847_run32 := by decide +kernel

private theorem box17503_11_gram1847_run : box17503_11_gram1846_left.bind (run row17503Orientation.signs 36 0x90525042429654a39271435172514251903164802150a31097a895a875a893a853a850a891a4605284a154a140a1a941a031a31091a851a850a886a751a495a3a18387a154a1a081) = box17503_11_gram1847_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x90525042429654a39271435172514251903164802150a31097a895a875a893a853a850a891a4605284a154a140a1a941a031a31091a851a850a886a751a495a3a18387a154a1a081 box17503_11_gram1847_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x90525042429654a39271435172514251903164802150a31097a895a875a893a853a850a891a4605284a154a140a1a941a031a31091a851a8 box17503_11_gram1847_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x90525042429654a39271435172514251903164802150a31097a895a875a893a853a850a891a46052 box17503_11_gram1847_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x90525042429654a39271435172514251903164802150a310 box17503_11_gram1847_run24_eq (box17503_11_gram1847_run32_eq))))

def box17503_11_gram1847 : Tree 11 := .close 36 0x90525042429654a39271435172514251903164802150a31097a895a875a893a853a850a891a4605284a154a140a1a941a031a31091a851a850a886a751a495a3a18387a154a1a081
private theorem box17503_11_gram1847_checked : box17503_11_gram1847.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1846_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1847_run (by decide +kernel)

private def box17503_11_gram1848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1846_right.bind (run row17503Orientation.signs 8 0x93a8a94384a1438184a3a183438184a34381a371a03193a853a884a37183a94384a1438187a384a3a1834381a37184a37183438187a395a384a1a941))).map Grid.toRows)
private def box17503_11_gram1848_run0 : Option (Grid 11) := box17503_11_gram1848_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1848_run0_eq : (box17503_11_gram1846_right.bind (run row17503Orientation.signs 8 0x93a8a94384a1438184a3a183438184a34381a371a03193a853a884a37183a94384a1438187a384a3a1834381a37184a37183438187a395a384a1a941)) = box17503_11_gram1848_run0 := by decide +kernel

private def box17503_11_gram1848_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1848_run0.bind (run row17503Orientation.signs 8 0x93a8a94384a1438184a3a183438184a34381a371a03193a853a884a37183a94384a1438187a384a3a1834381))).map Grid.toRows)
private def box17503_11_gram1848_run8 : Option (Grid 11) := box17503_11_gram1848_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1848_run8_eq : (box17503_11_gram1848_run0.bind (run row17503Orientation.signs 8 0x93a8a94384a1438184a3a183438184a34381a371a03193a853a884a37183a94384a1438187a384a3a1834381)) = box17503_11_gram1848_run8 := by decide +kernel

private def box17503_11_gram1848_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1848_run8.bind (run row17503Orientation.signs 8 0x93a8a94384a1438184a3a183438184a34381a371a03193a853a884a3))).map Grid.toRows)
private def box17503_11_gram1848_run16 : Option (Grid 11) := box17503_11_gram1848_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1848_run16_eq : (box17503_11_gram1848_run8.bind (run row17503Orientation.signs 8 0x93a8a94384a1438184a3a183438184a34381a371a03193a853a884a3)) = box17503_11_gram1848_run16 := by decide +kernel

private def box17503_11_gram1848_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1848_run16.bind (run row17503Orientation.signs 6 0x93a8a94384a1438184a3a183))).map Grid.toRows)
private def box17503_11_gram1848_run24 : Option (Grid 11) := box17503_11_gram1848_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1848_run24_eq : (box17503_11_gram1848_run16.bind (run row17503Orientation.signs 6 0x93a8a94384a1438184a3a183)) = box17503_11_gram1848_run24 := by decide +kernel

private theorem box17503_11_gram1848_run : box17503_11_gram1846_right.bind (run row17503Orientation.signs 30 0x93a8a94384a1438184a3a183438184a34381a371a03193a853a884a37183a94384a1438187a384a3a1834381a37184a37183438187a395a384a1a941) = box17503_11_gram1848_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x93a8a94384a1438184a3a183438184a34381a371a03193a853a884a37183a94384a1438187a384a3a1834381a37184a37183438187a395a384a1a941 box17503_11_gram1848_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x93a8a94384a1438184a3a183438184a34381a371a03193a853a884a37183a94384a1438187a384a3a1834381 box17503_11_gram1848_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x93a8a94384a1438184a3a183438184a34381a371a03193a853a884a3 box17503_11_gram1848_run16_eq (box17503_11_gram1848_run24_eq)))

private def box17503_11_gram1848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1848_run24 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1848_left : Option (Grid 11) := box17503_11_gram1848_leftRows.map Grid.ofRows
private theorem box17503_11_gram1848_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1848_run24 0 0 1 8 (163049309957412) false = box17503_11_gram1848_left := by decide +kernel

private def box17503_11_gram1848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1848_run24 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1848_right : Option (Grid 11) := box17503_11_gram1848_rightRows.map Grid.ofRows
private theorem box17503_11_gram1848_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1848_run24 0 0 1 8 (163049309957412) true = box17503_11_gram1848_right := by decide +kernel

private def box17503_11_gram1849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1848_left.bind (run row17503Orientation.signs 8 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a08490648091802130321097a895a875a893a851a886a7a697329591a451a487a384a354a3a293a1837183a9439052605284a140a143819081a3719271a2517251a031215097a895a875a893a853a851a850a891a451a487a384a354a3a1837183a94387a184a1a3814381a08190318031))).map Grid.toRows)
private def box17503_11_gram1849_run0 : Option (Grid 11) := box17503_11_gram1849_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1849_run0_eq : (box17503_11_gram1848_left.bind (run row17503Orientation.signs 8 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a08490648091802130321097a895a875a893a851a886a7a697329591a451a487a384a354a3a293a1837183a9439052605284a140a143819081a3719271a2517251a031215097a895a875a893a853a851a850a891a451a487a384a354a3a1837183a94387a184a1a3814381a08190318031)) = box17503_11_gram1849_run0 := by decide +kernel

private def box17503_11_gram1849_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1849_run0.bind (run row17503Orientation.signs 8 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a08490648091802130321097a895a875a893a851a886a7a697329591a451a487a384a354a3a293a1837183a9439052605284a140a143819081a3719271a2517251a031215097a895a875a893a853a851a850a891a451a487a384a354a3a1837183))).map Grid.toRows)
private def box17503_11_gram1849_run8 : Option (Grid 11) := box17503_11_gram1849_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1849_run8_eq : (box17503_11_gram1849_run0.bind (run row17503Orientation.signs 8 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a08490648091802130321097a895a875a893a851a886a7a697329591a451a487a384a354a3a293a1837183a9439052605284a140a143819081a3719271a2517251a031215097a895a875a893a853a851a850a891a451a487a384a354a3a1837183)) = box17503_11_gram1849_run8 := by decide +kernel

private def box17503_11_gram1849_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1849_run8.bind (run row17503Orientation.signs 8 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a08490648091802130321097a895a875a893a851a886a7a697329591a451a487a384a354a3a293a1837183a9439052605284a140a143819081a3719271a2517251a031215097a895a875a893a853a851a8))).map Grid.toRows)
private def box17503_11_gram1849_run16 : Option (Grid 11) := box17503_11_gram1849_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1849_run16_eq : (box17503_11_gram1849_run8.bind (run row17503Orientation.signs 8 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a08490648091802130321097a895a875a893a851a886a7a697329591a451a487a384a354a3a293a1837183a9439052605284a140a143819081a3719271a2517251a031215097a895a875a893a853a851a8)) = box17503_11_gram1849_run16 := by decide +kernel

private def box17503_11_gram1849_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1849_run16.bind (run row17503Orientation.signs 8 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a08490648091802130321097a895a875a893a851a886a7a697329591a451a487a384a354a3a293a1837183a9439052605284a140a143819081a3719271a2517251))).map Grid.toRows)
private def box17503_11_gram1849_run24 : Option (Grid 11) := box17503_11_gram1849_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1849_run24_eq : (box17503_11_gram1849_run16.bind (run row17503Orientation.signs 8 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a08490648091802130321097a895a875a893a851a886a7a697329591a451a487a384a354a3a293a1837183a9439052605284a140a143819081a3719271a2517251)) = box17503_11_gram1849_run24 := by decide +kernel

private def box17503_11_gram1849_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1849_run24.bind (run row17503Orientation.signs 8 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a08490648091802130321097a895a875a893a851a886a7a697329591a451a487a384a354a3a293a1837183a94390526052))).map Grid.toRows)
private def box17503_11_gram1849_run32 : Option (Grid 11) := box17503_11_gram1849_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1849_run32_eq : (box17503_11_gram1849_run24.bind (run row17503Orientation.signs 8 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a08490648091802130321097a895a875a893a851a886a7a697329591a451a487a384a354a3a293a1837183a94390526052)) = box17503_11_gram1849_run32 := by decide +kernel

private def box17503_11_gram1849_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1849_run32.bind (run row17503Orientation.signs 8 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a08490648091802130321097a895a875a893a851a886a7a697329591a451a487a3))).map Grid.toRows)
private def box17503_11_gram1849_run40 : Option (Grid 11) := box17503_11_gram1849_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1849_run40_eq : (box17503_11_gram1849_run32.bind (run row17503Orientation.signs 8 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a08490648091802130321097a895a875a893a851a886a7a697329591a451a487a3)) = box17503_11_gram1849_run40 := by decide +kernel

private def box17503_11_gram1849_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1849_run40.bind (run row17503Orientation.signs 8 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a08490648091802130321097a895a875a8))).map Grid.toRows)
private def box17503_11_gram1849_run48 : Option (Grid 11) := box17503_11_gram1849_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1849_run48_eq : (box17503_11_gram1849_run40.bind (run row17503Orientation.signs 8 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a08490648091802130321097a895a875a8)) = box17503_11_gram1849_run48 := by decide +kernel

private def box17503_11_gram1849_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1849_run48.bind (run row17503Orientation.signs 8 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a0))).map Grid.toRows)
private def box17503_11_gram1849_run56 : Option (Grid 11) := box17503_11_gram1849_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1849_run56_eq : (box17503_11_gram1849_run48.bind (run row17503Orientation.signs 8 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a0)) = box17503_11_gram1849_run56 := by decide +kernel

private def box17503_11_gram1849_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1849_run56.bind (run row17503Orientation.signs 8 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a18491))).map Grid.toRows)
private def box17503_11_gram1849_run64 : Option (Grid 11) := box17503_11_gram1849_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1849_run64_eq : (box17503_11_gram1849_run56.bind (run row17503Orientation.signs 8 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a18491)) = box17503_11_gram1849_run64 := by decide +kernel

private def box17503_11_gram1849_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1849_run64.bind (run row17503Orientation.signs 8 0x82909280824092304230842032a8429682a5))).map Grid.toRows)
private def box17503_11_gram1849_run72 : Option (Grid 11) := box17503_11_gram1849_run72Rows.map Grid.ofRows
private theorem box17503_11_gram1849_run72_eq : (box17503_11_gram1849_run64.bind (run row17503Orientation.signs 8 0x82909280824092304230842032a8429682a5)) = box17503_11_gram1849_run72 := by decide +kernel

private def box17503_11_gram1849_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1849_run72.bind (run row17503Orientation.signs 1 0x8290))).map Grid.toRows)
private def box17503_11_gram1849_run80 : Option (Grid 11) := box17503_11_gram1849_run80Rows.map Grid.ofRows
private theorem box17503_11_gram1849_run80_eq : (box17503_11_gram1849_run72.bind (run row17503Orientation.signs 1 0x8290)) = box17503_11_gram1849_run80 := by decide +kernel

private theorem box17503_11_gram1849_run : box17503_11_gram1848_left.bind (run row17503Orientation.signs 81 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a08490648091802130321097a895a875a893a851a886a7a697329591a451a487a384a354a3a293a1837183a9439052605284a140a143819081a3719271a2517251a031215097a895a875a893a853a851a850a891a451a487a384a354a3a1837183a94387a184a1a3814381a08190318031) = box17503_11_gram1849_run80 :=
  run_from_eq row17503Orientation.signs 8 73 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a08490648091802130321097a895a875a893a851a886a7a697329591a451a487a384a354a3a293a1837183a9439052605284a140a143819081a3719271a2517251a031215097a895a875a893a853a851a850a891a451a487a384a354a3a1837183a94387a184a1a3814381a08190318031 box17503_11_gram1849_run0_eq (run_from_eq row17503Orientation.signs 8 65 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a08490648091802130321097a895a875a893a851a886a7a697329591a451a487a384a354a3a293a1837183a9439052605284a140a143819081a3719271a2517251a031215097a895a875a893a853a851a850a891a451a487a384a354a3a1837183 box17503_11_gram1849_run8_eq (run_from_eq row17503Orientation.signs 8 57 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a08490648091802130321097a895a875a893a851a886a7a697329591a451a487a384a354a3a293a1837183a9439052605284a140a143819081a3719271a2517251a031215097a895a875a893a853a851a8 box17503_11_gram1849_run16_eq (run_from_eq row17503Orientation.signs 8 49 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a08490648091802130321097a895a875a893a851a886a7a697329591a451a487a384a354a3a293a1837183a9439052605284a140a143819081a3719271a2517251 box17503_11_gram1849_run24_eq (run_from_eq row17503Orientation.signs 8 41 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a08490648091802130321097a895a875a893a851a886a7a697329591a451a487a384a354a3a293a1837183a94390526052 box17503_11_gram1849_run32_eq (run_from_eq row17503Orientation.signs 8 33 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a08490648091802130321097a895a875a893a851a886a7a697329591a451a487a3 box17503_11_gram1849_run40_eq (run_from_eq row17503Orientation.signs 8 25 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a08490648091802130321097a895a875a8 box17503_11_gram1849_run48_eq (run_from_eq row17503Orientation.signs 8 17 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a0 box17503_11_gram1849_run56_eq (run_from_eq row17503Orientation.signs 8 9 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a18491 box17503_11_gram1849_run64_eq (run_from_eq row17503Orientation.signs 8 1 0x82909280824092304230842032a8429682a5 box17503_11_gram1849_run72_eq (box17503_11_gram1849_run80_eq))))))))))

def box17503_11_gram1849 : Tree 11 := .close 81 0x82909280824092304230842032a8429682a5a28584a3a2934093a943905240a184914381a371927172514251a031903182a08490648091802130321097a895a875a893a851a886a7a697329591a451a487a384a354a3a293a1837183a9439052605284a140a143819081a3719271a2517251a031215097a895a875a893a853a851a850a891a451a487a384a354a3a1837183a94387a184a1a3814381a08190318031
private theorem box17503_11_gram1849_checked : box17503_11_gram1849.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1848_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1849_run (by decide +kernel)

private def box17503_11_gram1850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1848_right.bind (run row17503Orientation.signs 8 0x9320321032a993a8219882a591a492a3a293a943905243819271a2518251725190312150a31097a895a875a893a891a851a850a891a451a484a354a3a183a94387a184a1a3814381a0818031))).map Grid.toRows)
private def box17503_11_gram1850_run0 : Option (Grid 11) := box17503_11_gram1850_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1850_run0_eq : (box17503_11_gram1848_right.bind (run row17503Orientation.signs 8 0x9320321032a993a8219882a591a492a3a293a943905243819271a2518251725190312150a31097a895a875a893a891a851a850a891a451a484a354a3a183a94387a184a1a3814381a0818031)) = box17503_11_gram1850_run0 := by decide +kernel

private def box17503_11_gram1850_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1850_run0.bind (run row17503Orientation.signs 8 0x9320321032a993a8219882a591a492a3a293a943905243819271a2518251725190312150a31097a895a875a893a891a851a850a891a451a484a354a3))).map Grid.toRows)
private def box17503_11_gram1850_run8 : Option (Grid 11) := box17503_11_gram1850_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1850_run8_eq : (box17503_11_gram1850_run0.bind (run row17503Orientation.signs 8 0x9320321032a993a8219882a591a492a3a293a943905243819271a2518251725190312150a31097a895a875a893a891a851a850a891a451a484a354a3)) = box17503_11_gram1850_run8 := by decide +kernel

private def box17503_11_gram1850_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1850_run8.bind (run row17503Orientation.signs 8 0x9320321032a993a8219882a591a492a3a293a943905243819271a2518251725190312150a31097a895a875a8))).map Grid.toRows)
private def box17503_11_gram1850_run16 : Option (Grid 11) := box17503_11_gram1850_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1850_run16_eq : (box17503_11_gram1850_run8.bind (run row17503Orientation.signs 8 0x9320321032a993a8219882a591a492a3a293a943905243819271a2518251725190312150a31097a895a875a8)) = box17503_11_gram1850_run16 := by decide +kernel

private def box17503_11_gram1850_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1850_run16.bind (run row17503Orientation.signs 8 0x9320321032a993a8219882a591a492a3a293a943905243819271a251))).map Grid.toRows)
private def box17503_11_gram1850_run24 : Option (Grid 11) := box17503_11_gram1850_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1850_run24_eq : (box17503_11_gram1850_run16.bind (run row17503Orientation.signs 8 0x9320321032a993a8219882a591a492a3a293a943905243819271a251)) = box17503_11_gram1850_run24 := by decide +kernel

private def box17503_11_gram1850_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1850_run24.bind (run row17503Orientation.signs 6 0x9320321032a993a8219882a5))).map Grid.toRows)
private def box17503_11_gram1850_run32 : Option (Grid 11) := box17503_11_gram1850_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1850_run32_eq : (box17503_11_gram1850_run24.bind (run row17503Orientation.signs 6 0x9320321032a993a8219882a5)) = box17503_11_gram1850_run32 := by decide +kernel

private theorem box17503_11_gram1850_run : box17503_11_gram1848_right.bind (run row17503Orientation.signs 38 0x9320321032a993a8219882a591a492a3a293a943905243819271a2518251725190312150a31097a895a875a893a891a851a850a891a451a484a354a3a183a94387a184a1a3814381a0818031) = box17503_11_gram1850_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x9320321032a993a8219882a591a492a3a293a943905243819271a2518251725190312150a31097a895a875a893a891a851a850a891a451a484a354a3a183a94387a184a1a3814381a0818031 box17503_11_gram1850_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x9320321032a993a8219882a591a492a3a293a943905243819271a2518251725190312150a31097a895a875a893a891a851a850a891a451a484a354a3 box17503_11_gram1850_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x9320321032a993a8219882a591a492a3a293a943905243819271a2518251725190312150a31097a895a875a8 box17503_11_gram1850_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x9320321032a993a8219882a591a492a3a293a943905243819271a251 box17503_11_gram1850_run24_eq (box17503_11_gram1850_run32_eq))))

def box17503_11_gram1850 : Tree 11 := .close 38 0x9320321032a993a8219882a591a492a3a293a943905243819271a2518251725190312150a31097a895a875a893a891a851a850a891a451a484a354a3a183a94387a184a1a3814381a0818031
private theorem box17503_11_gram1850_checked : box17503_11_gram1850.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1848_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1850_run (by decide +kernel)

def box17503_11_gram1848 : Tree 11 := .split 30 0x93a8a94384a1438184a3a183438184a34381a371a03193a853a884a37183a94384a1438187a384a3a1834381a37184a37183438187a395a384a1a941 1 8 (163049309957412) box17503_11_gram1849 box17503_11_gram1850
private theorem box17503_11_gram1848_checked : box17503_11_gram1848.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1846_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1848_run box17503_11_gram1848_left_eq box17503_11_gram1848_right_eq box17503_11_gram1849_checked box17503_11_gram1850_checked

def box17503_11_gram1846 : Tree 11 := .split 20 0x93a853a891a4a371a94191a4a1837183a371a941503153a887a3a183a3715198718387a184918031 8 10 (-62136645636466) box17503_11_gram1847 box17503_11_gram1848
private theorem box17503_11_gram1846_checked : box17503_11_gram1846.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1845_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1846_run box17503_11_gram1846_left_eq box17503_11_gram1846_right_eq box17503_11_gram1847_checked box17503_11_gram1848_checked

private def box17503_11_gram1851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1845_right.bind (run row17503Orientation.signs 1 0xa581))).map Grid.toRows)
private def box17503_11_gram1851_run0 : Option (Grid 11) := box17503_11_gram1851_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1851_run0_eq : (box17503_11_gram1845_right.bind (run row17503Orientation.signs 1 0xa581)) = box17503_11_gram1851_run0 := by decide +kernel

private theorem box17503_11_gram1851_run : box17503_11_gram1845_right.bind (run row17503Orientation.signs 1 0xa581) = box17503_11_gram1851_run0 :=
  box17503_11_gram1851_run0_eq

def box17503_11_gram1851 : Tree 11 := .close 1 0xa581
private theorem box17503_11_gram1851_checked : box17503_11_gram1851.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1845_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1851_run (by decide +kernel)

def box17503_11_gram1845 : Tree 11 := .split 0 0x0 1 8 (175158244879040) box17503_11_gram1846 box17503_11_gram1851
private theorem box17503_11_gram1845_checked : box17503_11_gram1845.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1843_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1845_run box17503_11_gram1845_left_eq box17503_11_gram1845_right_eq box17503_11_gram1846_checked box17503_11_gram1851_checked

def box17503_11_gram1843 : Tree 11 := .split 14 0x51a491a454a1a941519891a451a454a1a94191a8519851a4a341a031 8 10 (-74612961007905) box17503_11_gram1844 box17503_11_gram1845
theorem box17503_11_gram1843_checked : box17503_11_gram1843.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1795_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1843_run box17503_11_gram1843_left_eq box17503_11_gram1843_right_eq box17503_11_gram1844_checked box17503_11_gram1845_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
