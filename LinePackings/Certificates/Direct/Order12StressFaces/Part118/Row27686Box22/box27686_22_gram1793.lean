module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1777_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_22_gram1793_run0 : Option (Grid 12) := box27686_22_gram1793_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1793_run0_eq : (box27686_22_gram1777_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_22_gram1793_run0 := by decide +kernel

private theorem box27686_22_gram1793_run : box27686_22_gram1777_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_22_gram1793_run0 :=
  box27686_22_gram1793_run0_eq

private def box27686_22_gram1793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1793_run0 0 0 1 7 (-59722300216938) false).map Grid.toRows)
private def box27686_22_gram1793_left : Option (Grid 12) := box27686_22_gram1793_leftRows.map Grid.ofRows
private theorem box27686_22_gram1793_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1793_run0 0 0 1 7 (-59722300216938) false = box27686_22_gram1793_left := by decide +kernel

private def box27686_22_gram1793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1793_run0 0 0 1 7 (-59722300216938) true).map Grid.toRows)
private def box27686_22_gram1793_right : Option (Grid 12) := box27686_22_gram1793_rightRows.map Grid.ofRows
private theorem box27686_22_gram1793_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1793_run0 0 0 1 7 (-59722300216938) true = box27686_22_gram1793_right := by decide +kernel

private def box27686_22_gram1794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1793_left.bind (run row27686Orientation.signs 8 0x4031327021735073914375a143717031))).map Grid.toRows)
private def box27686_22_gram1794_run0 : Option (Grid 12) := box27686_22_gram1794_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1794_run0_eq : (box27686_22_gram1793_left.bind (run row27686Orientation.signs 8 0x4031327021735073914375a143717031)) = box27686_22_gram1794_run0 := by decide +kernel

private theorem box27686_22_gram1794_run : box27686_22_gram1793_left.bind (run row27686Orientation.signs 8 0x4031327021735073914375a143717031) = box27686_22_gram1794_run0 :=
  box27686_22_gram1794_run0_eq

private def box27686_22_gram1794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1794_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1794_left : Option (Grid 12) := box27686_22_gram1794_leftRows.map Grid.ofRows
private theorem box27686_22_gram1794_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1794_run0 0 0 1 10 (128174959840615) false = box27686_22_gram1794_left := by decide +kernel

private def box27686_22_gram1794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1794_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1794_right : Option (Grid 12) := box27686_22_gram1794_rightRows.map Grid.ofRows
private theorem box27686_22_gram1794_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1794_run0 0 0 1 10 (128174959840615) true = box27686_22_gram1794_right := by decide +kernel

private def box27686_22_gram1795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1794_left.bind (run row27686Orientation.signs 32 0xb398b198b597b18481939173b78140819571847187419731903184909840b198b1849174b7939783b1838273807387a184a1903184908193917390319840b39891749783807387a181939173984091749783807387a18193917384a091749783807387a198408193917384a021a09174978387a1a0515031849381935471537198a0a94087a380a3a273a07375a1a471a371a051))).map Grid.toRows)
private def box27686_22_gram1795_run0 : Option (Grid 12) := box27686_22_gram1795_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1795_run0_eq : (box27686_22_gram1794_left.bind (run row27686Orientation.signs 32 0xb398b198b597b18481939173b78140819571847187419731903184909840b198b1849174b7939783b1838273807387a184a1903184908193917390319840b39891749783807387a181939173984091749783807387a18193917384a091749783807387a198408193917384a021a09174978387a1a0515031849381935471537198a0a94087a380a3a273a07375a1a471a371a051)) = box27686_22_gram1795_run0 := by decide +kernel

private def box27686_22_gram1795_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1795_run0.bind (run row27686Orientation.signs 32 0xb398b198b597b18481939173b78140819571847187419731903184909840b198b1849174b7939783b1838273807387a184a1903184908193917390319840b39891749783807387a1819391739840917497838073))).map Grid.toRows)
private def box27686_22_gram1795_run32 : Option (Grid 12) := box27686_22_gram1795_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1795_run32_eq : (box27686_22_gram1795_run0.bind (run row27686Orientation.signs 32 0xb398b198b597b18481939173b78140819571847187419731903184909840b198b1849174b7939783b1838273807387a184a1903184908193917390319840b39891749783807387a1819391739840917497838073)) = box27686_22_gram1795_run32 := by decide +kernel

private def box27686_22_gram1795_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1795_run32.bind (run row27686Orientation.signs 10 0xb398b198b597b18481939173b781408195718471))).map Grid.toRows)
private def box27686_22_gram1795_run64 : Option (Grid 12) := box27686_22_gram1795_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1795_run64_eq : (box27686_22_gram1795_run32.bind (run row27686Orientation.signs 10 0xb398b198b597b18481939173b781408195718471)) = box27686_22_gram1795_run64 := by decide +kernel

private theorem box27686_22_gram1795_run : box27686_22_gram1794_left.bind (run row27686Orientation.signs 74 0xb398b198b597b18481939173b78140819571847187419731903184909840b198b1849174b7939783b1838273807387a184a1903184908193917390319840b39891749783807387a181939173984091749783807387a18193917384a091749783807387a198408193917384a021a09174978387a1a0515031849381935471537198a0a94087a380a3a273a07375a1a471a371a051) = box27686_22_gram1795_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0xb398b198b597b18481939173b78140819571847187419731903184909840b198b1849174b7939783b1838273807387a184a1903184908193917390319840b39891749783807387a181939173984091749783807387a18193917384a091749783807387a198408193917384a021a09174978387a1a0515031849381935471537198a0a94087a380a3a273a07375a1a471a371a051 box27686_22_gram1795_run0_eq (run_from_eq row27686Orientation.signs 32 10 0xb398b198b597b18481939173b78140819571847187419731903184909840b198b1849174b7939783b1838273807387a184a1903184908193917390319840b39891749783807387a1819391739840917497838073 box27686_22_gram1795_run32_eq (box27686_22_gram1795_run64_eq))

private def box27686_22_gram1795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1795_run64 0 0 3 7 (83602503931771) false).map Grid.toRows)
private def box27686_22_gram1795_left : Option (Grid 12) := box27686_22_gram1795_leftRows.map Grid.ofRows
private theorem box27686_22_gram1795_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1795_run64 0 0 3 7 (83602503931771) false = box27686_22_gram1795_left := by decide +kernel

private def box27686_22_gram1795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1795_run64 0 0 3 7 (83602503931771) true).map Grid.toRows)
private def box27686_22_gram1795_right : Option (Grid 12) := box27686_22_gram1795_rightRows.map Grid.ofRows
private theorem box27686_22_gram1795_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1795_run64 0 0 3 7 (83602503931771) true = box27686_22_gram1795_right := by decide +kernel

private def box27686_22_gram1796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1795_left.bind (run row27686Orientation.signs 32 0xb094b054b573b453b792b562b062605254a14391b481a481b28140819731503192a08490a9802180a9409840b398b19884a743a782a752b6b265b184917481939783b273a2738273527391738173a0738073607287a1b781a481a0814081a37153718731903180317031849032709840))).map Grid.toRows)
private def box27686_22_gram1796_run0 : Option (Grid 12) := box27686_22_gram1796_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1796_run0_eq : (box27686_22_gram1795_left.bind (run row27686Orientation.signs 32 0xb094b054b573b453b792b562b062605254a14391b481a481b28140819731503192a08490a9802180a9409840b398b19884a743a782a752b6b265b184917481939783b273a2738273527391738173a0738073607287a1b781a481a0814081a37153718731903180317031849032709840)) = box27686_22_gram1796_run0 := by decide +kernel

private def box27686_22_gram1796_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1796_run0.bind (run row27686Orientation.signs 24 0xb094b054b573b453b792b562b062605254a14391b481a481b28140819731503192a08490a9802180a9409840b398b198))).map Grid.toRows)
private def box27686_22_gram1796_run32 : Option (Grid 12) := box27686_22_gram1796_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1796_run32_eq : (box27686_22_gram1796_run0.bind (run row27686Orientation.signs 24 0xb094b054b573b453b792b562b062605254a14391b481a481b28140819731503192a08490a9802180a9409840b398b198)) = box27686_22_gram1796_run32 := by decide +kernel

private theorem box27686_22_gram1796_run : box27686_22_gram1795_left.bind (run row27686Orientation.signs 56 0xb094b054b573b453b792b562b062605254a14391b481a481b28140819731503192a08490a9802180a9409840b398b19884a743a782a752b6b265b184917481939783b273a2738273527391738173a0738073607287a1b781a481a0814081a37153718731903180317031849032709840) = box27686_22_gram1796_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xb094b054b573b453b792b562b062605254a14391b481a481b28140819731503192a08490a9802180a9409840b398b19884a743a782a752b6b265b184917481939783b273a2738273527391738173a0738073607287a1b781a481a0814081a37153718731903180317031849032709840 box27686_22_gram1796_run0_eq (box27686_22_gram1796_run32_eq)

def box27686_22_gram1796 : Tree 12 := .close 56 0xb094b054b573b453b792b562b062605254a14391b481a481b28140819731503192a08490a9802180a9409840b398b19884a743a782a752b6b265b184917481939783b273a2738273527391738173a0738073607287a1b781a481a0814081a37153718731903180317031849032709840
private theorem box27686_22_gram1796_checked : box27686_22_gram1796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1795_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1796_run (by decide +kernel)

private def box27686_22_gram1797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1795_right.bind (run row27686Orientation.signs 6 0x52b65273b281537182718731))).map Grid.toRows)
private def box27686_22_gram1797_run0 : Option (Grid 12) := box27686_22_gram1797_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1797_run0_eq : (box27686_22_gram1795_right.bind (run row27686Orientation.signs 6 0x52b65273b281537182718731)) = box27686_22_gram1797_run0 := by decide +kernel

private theorem box27686_22_gram1797_run : box27686_22_gram1795_right.bind (run row27686Orientation.signs 6 0x52b65273b281537182718731) = box27686_22_gram1797_run0 :=
  box27686_22_gram1797_run0_eq

def box27686_22_gram1797 : Tree 12 := .close 6 0x52b65273b281537182718731
private theorem box27686_22_gram1797_checked : box27686_22_gram1797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1795_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1797_run (by decide +kernel)

def box27686_22_gram1795 : Tree 12 := .split 74 0xb398b198b597b18481939173b78140819571847187419731903184909840b198b1849174b7939783b1838273807387a184a1903184908193917390319840b39891749783807387a181939173984091749783807387a18193917384a091749783807387a198408193917384a021a09174978387a1a0515031849381935471537198a0a94087a380a3a273a07375a1a471a371a051 3 7 (83602503931771) box27686_22_gram1796 box27686_22_gram1797
private theorem box27686_22_gram1795_checked : box27686_22_gram1795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1794_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1795_run box27686_22_gram1795_left_eq box27686_22_gram1795_right_eq box27686_22_gram1796_checked box27686_22_gram1797_checked

private def box27686_22_gram1798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1794_right.bind (run row27686Orientation.signs 9 0x98a0a940807387a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_22_gram1798_run0 : Option (Grid 12) := box27686_22_gram1798_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1798_run0_eq : (box27686_22_gram1794_right.bind (run row27686Orientation.signs 9 0x98a0a940807387a3a07375a1a471a371a051)) = box27686_22_gram1798_run0 := by decide +kernel

private theorem box27686_22_gram1798_run : box27686_22_gram1794_right.bind (run row27686Orientation.signs 9 0x98a0a940807387a3a07375a1a471a371a051) = box27686_22_gram1798_run0 :=
  box27686_22_gram1798_run0_eq

private def box27686_22_gram1798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1798_run0 0 0 3 7 (83602503931771) false).map Grid.toRows)
private def box27686_22_gram1798_left : Option (Grid 12) := box27686_22_gram1798_leftRows.map Grid.ofRows
private theorem box27686_22_gram1798_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1798_run0 0 0 3 7 (83602503931771) false = box27686_22_gram1798_left := by decide +kernel

private def box27686_22_gram1798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1798_run0 0 0 3 7 (83602503931771) true).map Grid.toRows)
private def box27686_22_gram1798_right : Option (Grid 12) := box27686_22_gram1798_rightRows.map Grid.ofRows
private theorem box27686_22_gram1798_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1798_run0 0 0 3 7 (83602503931771) true = box27686_22_gram1798_right := by decide +kernel

private def box27686_22_gram1799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1798_left.bind (run row27686Orientation.signs 32 0x5296967597659671762196b861a5a621862161a5a62161a5a6536352984082a78073637287417692847192a39783a2738273527387a19571874192a032a0a94097408493819397832173984391439043a0515031403184a0327043a78493a983a37153717031))).map Grid.toRows)
private def box27686_22_gram1799_run0 : Option (Grid 12) := box27686_22_gram1799_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1799_run0_eq : (box27686_22_gram1798_left.bind (run row27686Orientation.signs 32 0x5296967597659671762196b861a5a621862161a5a62161a5a6536352984082a78073637287417692847192a39783a2738273527387a19571874192a032a0a94097408493819397832173984391439043a0515031403184a0327043a78493a983a37153717031)) = box27686_22_gram1799_run0 := by decide +kernel

private def box27686_22_gram1799_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1799_run0.bind (run row27686Orientation.signs 19 0x5296967597659671762196b861a5a621862161a5a62161a5a6536352984082a7807363728741))).map Grid.toRows)
private def box27686_22_gram1799_run32 : Option (Grid 12) := box27686_22_gram1799_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1799_run32_eq : (box27686_22_gram1799_run0.bind (run row27686Orientation.signs 19 0x5296967597659671762196b861a5a621862161a5a62161a5a6536352984082a7807363728741)) = box27686_22_gram1799_run32 := by decide +kernel

private theorem box27686_22_gram1799_run : box27686_22_gram1798_left.bind (run row27686Orientation.signs 51 0x5296967597659671762196b861a5a621862161a5a62161a5a6536352984082a78073637287417692847192a39783a2738273527387a19571874192a032a0a94097408493819397832173984391439043a0515031403184a0327043a78493a983a37153717031) = box27686_22_gram1799_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x5296967597659671762196b861a5a621862161a5a62161a5a6536352984082a78073637287417692847192a39783a2738273527387a19571874192a032a0a94097408493819397832173984391439043a0515031403184a0327043a78493a983a37153717031 box27686_22_gram1799_run0_eq (box27686_22_gram1799_run32_eq)

def box27686_22_gram1799 : Tree 12 := .close 51 0x5296967597659671762196b861a5a621862161a5a62161a5a6536352984082a78073637287417692847192a39783a2738273527387a19571874192a032a0a94097408493819397832173984391439043a0515031403184a0327043a78493a983a37153717031
private theorem box27686_22_gram1799_checked : box27686_22_gram1799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1798_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1799_run (by decide +kernel)

private def box27686_22_gram1800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1798_right.bind (run row27686Orientation.signs 21 0x637282737653615287a18493819352732173914364726372403142a0327043a7a273a371537132717031))).map Grid.toRows)
private def box27686_22_gram1800_run0 : Option (Grid 12) := box27686_22_gram1800_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1800_run0_eq : (box27686_22_gram1798_right.bind (run row27686Orientation.signs 21 0x637282737653615287a18493819352732173914364726372403142a0327043a7a273a371537132717031)) = box27686_22_gram1800_run0 := by decide +kernel

private theorem box27686_22_gram1800_run : box27686_22_gram1798_right.bind (run row27686Orientation.signs 21 0x637282737653615287a18493819352732173914364726372403142a0327043a7a273a371537132717031) = box27686_22_gram1800_run0 :=
  box27686_22_gram1800_run0_eq

private def box27686_22_gram1800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1800_run0 0 0 1 7 (-65426688518911) false).map Grid.toRows)
private def box27686_22_gram1800_left : Option (Grid 12) := box27686_22_gram1800_leftRows.map Grid.ofRows
private theorem box27686_22_gram1800_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1800_run0 0 0 1 7 (-65426688518911) false = box27686_22_gram1800_left := by decide +kernel

private def box27686_22_gram1800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1800_run0 0 0 1 7 (-65426688518911) true).map Grid.toRows)
private def box27686_22_gram1800_right : Option (Grid 12) := box27686_22_gram1800_rightRows.map Grid.ofRows
private theorem box27686_22_gram1800_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1800_run0 0 0 1 7 (-65426688518911) true = box27686_22_gram1800_right := by decide +kernel

private def box27686_22_gram1801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1800_left.bind (run row27686Orientation.signs 32 0x98b696758675978385739843954387a19571547153718621762184a743a761a581932173a65376539143635287a175a1a471a371537143713271974187317531))).map Grid.toRows)
private def box27686_22_gram1801_run0 : Option (Grid 12) := box27686_22_gram1801_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1801_run0_eq : (box27686_22_gram1800_left.bind (run row27686Orientation.signs 32 0x98b696758675978385739843954387a19571547153718621762184a743a761a581932173a65376539143635287a175a1a471a371537143713271974187317531)) = box27686_22_gram1801_run0 := by decide +kernel

private theorem box27686_22_gram1801_run : box27686_22_gram1800_left.bind (run row27686Orientation.signs 32 0x98b696758675978385739843954387a19571547153718621762184a743a761a581932173a65376539143635287a175a1a471a371537143713271974187317531) = box27686_22_gram1801_run0 :=
  box27686_22_gram1801_run0_eq

def box27686_22_gram1801 : Tree 12 := .close 32 0x98b696758675978385739843954387a19571547153718621762184a743a761a581932173a65376539143635287a175a1a471a371537143713271974187317531
private theorem box27686_22_gram1801_checked : box27686_22_gram1801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1800_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1801_run (by decide +kernel)

private def box27686_22_gram1802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1800_right.bind (run row27686Orientation.signs 32 0x8654648285626481428185716471826187418621762184a086b996b882a761a596a384938193827321738073a65398439143635287a1547153718741862184a082a021a03270a94043a742a732a7a6758193a2735273a0738073914390438043a07275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_22_gram1802_run0 : Option (Grid 12) := box27686_22_gram1802_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1802_run0_eq : (box27686_22_gram1800_right.bind (run row27686Orientation.signs 32 0x8654648285626481428185716471826187418621762184a086b996b882a761a596a384938193827321738073a65398439143635287a1547153718741862184a082a021a03270a94043a742a732a7a6758193a2735273a0738073914390438043a07275a1a471a3716371537143717031)) = box27686_22_gram1802_run0 := by decide +kernel

private def box27686_22_gram1802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1802_run0.bind (run row27686Orientation.signs 24 0x8654648285626481428185716471826187418621762184a086b996b882a761a596a384938193827321738073a6539843))).map Grid.toRows)
private def box27686_22_gram1802_run32 : Option (Grid 12) := box27686_22_gram1802_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1802_run32_eq : (box27686_22_gram1802_run0.bind (run row27686Orientation.signs 24 0x8654648285626481428185716471826187418621762184a086b996b882a761a596a384938193827321738073a6539843)) = box27686_22_gram1802_run32 := by decide +kernel

private theorem box27686_22_gram1802_run : box27686_22_gram1800_right.bind (run row27686Orientation.signs 56 0x8654648285626481428185716471826187418621762184a086b996b882a761a596a384938193827321738073a65398439143635287a1547153718741862184a082a021a03270a94043a742a732a7a6758193a2735273a0738073914390438043a07275a1a471a3716371537143717031) = box27686_22_gram1802_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x8654648285626481428185716471826187418621762184a086b996b882a761a596a384938193827321738073a65398439143635287a1547153718741862184a082a021a03270a94043a742a732a7a6758193a2735273a0738073914390438043a07275a1a471a3716371537143717031 box27686_22_gram1802_run0_eq (box27686_22_gram1802_run32_eq)

def box27686_22_gram1802 : Tree 12 := .close 56 0x8654648285626481428185716471826187418621762184a086b996b882a761a596a384938193827321738073a65398439143635287a1547153718741862184a082a021a03270a94043a742a732a7a6758193a2735273a0738073914390438043a07275a1a471a3716371537143717031
private theorem box27686_22_gram1802_checked : box27686_22_gram1802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1800_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1802_run (by decide +kernel)

def box27686_22_gram1800 : Tree 12 := .split 21 0x637282737653615287a18493819352732173914364726372403142a0327043a7a273a371537132717031 1 7 (-65426688518911) box27686_22_gram1801 box27686_22_gram1802
private theorem box27686_22_gram1800_checked : box27686_22_gram1800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1798_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1800_run box27686_22_gram1800_left_eq box27686_22_gram1800_right_eq box27686_22_gram1801_checked box27686_22_gram1802_checked

def box27686_22_gram1798 : Tree 12 := .split 9 0x98a0a940807387a3a07375a1a471a371a051 3 7 (83602503931771) box27686_22_gram1799 box27686_22_gram1800
private theorem box27686_22_gram1798_checked : box27686_22_gram1798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1794_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1798_run box27686_22_gram1798_left_eq box27686_22_gram1798_right_eq box27686_22_gram1799_checked box27686_22_gram1800_checked

def box27686_22_gram1794 : Tree 12 := .split 8 0x4031327021735073914375a143717031 1 10 (128174959840615) box27686_22_gram1795 box27686_22_gram1798
private theorem box27686_22_gram1794_checked : box27686_22_gram1794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1793_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1794_run box27686_22_gram1794_left_eq box27686_22_gram1794_right_eq box27686_22_gram1795_checked box27686_22_gram1798_checked

private theorem box27686_22_gram1803_run : box27686_22_gram1793_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1793_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1793_right

private def box27686_22_gram1803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1793_right 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1803_left : Option (Grid 12) := box27686_22_gram1803_leftRows.map Grid.ofRows
private theorem box27686_22_gram1803_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1793_right 0 0 1 10 (128174959840615) false = box27686_22_gram1803_left := by decide +kernel

private def box27686_22_gram1803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1793_right 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1803_right : Option (Grid 12) := box27686_22_gram1803_rightRows.map Grid.ofRows
private theorem box27686_22_gram1803_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1793_right 0 0 1 10 (128174959840615) true = box27686_22_gram1803_right := by decide +kernel

private def box27686_22_gram1804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1803_left.bind (run row27686Orientation.signs 10 0x98408073403184a743a787a387a175a1a471a371))).map Grid.toRows)
private def box27686_22_gram1804_run0 : Option (Grid 12) := box27686_22_gram1804_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1804_run0_eq : (box27686_22_gram1803_left.bind (run row27686Orientation.signs 10 0x98408073403184a743a787a387a175a1a471a371)) = box27686_22_gram1804_run0 := by decide +kernel

private theorem box27686_22_gram1804_run : box27686_22_gram1803_left.bind (run row27686Orientation.signs 10 0x98408073403184a743a787a387a175a1a471a371) = box27686_22_gram1804_run0 :=
  box27686_22_gram1804_run0_eq

private def box27686_22_gram1804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1804_run0 0 0 3 7 (83602503931771) false).map Grid.toRows)
private def box27686_22_gram1804_left : Option (Grid 12) := box27686_22_gram1804_leftRows.map Grid.ofRows
private theorem box27686_22_gram1804_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1804_run0 0 0 3 7 (83602503931771) false = box27686_22_gram1804_left := by decide +kernel

private def box27686_22_gram1804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1804_run0 0 0 3 7 (83602503931771) true).map Grid.toRows)
private def box27686_22_gram1804_right : Option (Grid 12) := box27686_22_gram1804_rightRows.map Grid.ofRows
private theorem box27686_22_gram1804_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1804_run0 0 0 3 7 (83602503931771) true = box27686_22_gram1804_right := by decide +kernel

private def box27686_22_gram1805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1804_left.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b8617596718621762161a57692a62196b861a5a621862161a5a6536352984063728471978382738073769287a1973184a092a081939783a2735273217387a140313270a940984084938193a983a07391439043a072a371537143717031))).map Grid.toRows)
private def box27686_22_gram1805_run0 : Option (Grid 12) := box27686_22_gram1805_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1805_run0_eq : (box27686_22_gram1804_left.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b8617596718621762161a57692a62196b861a5a621862161a5a6536352984063728471978382738073769287a1973184a092a081939783a2735273217387a140313270a940984084938193a983a07391439043a072a371537143717031)) = box27686_22_gram1805_run0 := by decide +kernel

private def box27686_22_gram1805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1805_run0.bind (run row27686Orientation.signs 23 0x608280726072768160818261862186b996b8617596718621762161a57692a62196b861a5a621862161a5a6536352))).map Grid.toRows)
private def box27686_22_gram1805_run32 : Option (Grid 12) := box27686_22_gram1805_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1805_run32_eq : (box27686_22_gram1805_run0.bind (run row27686Orientation.signs 23 0x608280726072768160818261862186b996b8617596718621762161a57692a62196b861a5a621862161a5a6536352)) = box27686_22_gram1805_run32 := by decide +kernel

private theorem box27686_22_gram1805_run : box27686_22_gram1804_left.bind (run row27686Orientation.signs 55 0x608280726072768160818261862186b996b8617596718621762161a57692a62196b861a5a621862161a5a6536352984063728471978382738073769287a1973184a092a081939783a2735273217387a140313270a940984084938193a983a07391439043a072a371537143717031) = box27686_22_gram1805_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x608280726072768160818261862186b996b8617596718621762161a57692a62196b861a5a621862161a5a6536352984063728471978382738073769287a1973184a092a081939783a2735273217387a140313270a940984084938193a983a07391439043a072a371537143717031 box27686_22_gram1805_run0_eq (box27686_22_gram1805_run32_eq)

def box27686_22_gram1805 : Tree 12 := .close 55 0x608280726072768160818261862186b996b8617596718621762161a57692a62196b861a5a621862161a5a6536352984063728471978382738073769287a1973184a092a081939783a2735273217387a140313270a940984084938193a983a07391439043a072a371537143717031
private theorem box27686_22_gram1805_checked : box27686_22_gram1805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1804_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1805_run (by decide +kernel)

private def box27686_22_gram1806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1804_right.bind (run row27686Orientation.signs 14 0x9783637287a1819376539143637240313270984043a78493a3717031))).map Grid.toRows)
private def box27686_22_gram1806_run0 : Option (Grid 12) := box27686_22_gram1806_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1806_run0_eq : (box27686_22_gram1804_right.bind (run row27686Orientation.signs 14 0x9783637287a1819376539143637240313270984043a78493a3717031)) = box27686_22_gram1806_run0 := by decide +kernel

private theorem box27686_22_gram1806_run : box27686_22_gram1804_right.bind (run row27686Orientation.signs 14 0x9783637287a1819376539143637240313270984043a78493a3717031) = box27686_22_gram1806_run0 :=
  box27686_22_gram1806_run0_eq

private def box27686_22_gram1806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1806_run0 0 0 1 7 (-54017911914965) false).map Grid.toRows)
private def box27686_22_gram1806_left : Option (Grid 12) := box27686_22_gram1806_leftRows.map Grid.ofRows
private theorem box27686_22_gram1806_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1806_run0 0 0 1 7 (-54017911914965) false = box27686_22_gram1806_left := by decide +kernel

private def box27686_22_gram1806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1806_run0 0 0 1 7 (-54017911914965) true).map Grid.toRows)
private def box27686_22_gram1806_right : Option (Grid 12) := box27686_22_gram1806_rightRows.map Grid.ofRows
private theorem box27686_22_gram1806_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1806_run0 0 0 1 7 (-54017911914965) true = box27686_22_gram1806_right := by decide +kernel

private def box27686_22_gram1807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1806_left.bind (run row27686Orientation.signs 32 0x85628261862186b996b861a586738573827352732173a653984376929672635287a153719731873184a092a032a03270a9408193a9839783a2735273a073807391439043a07287a175a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_22_gram1807_run0 : Option (Grid 12) := box27686_22_gram1807_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1807_run0_eq : (box27686_22_gram1806_left.bind (run row27686Orientation.signs 32 0x85628261862186b996b861a586738573827352732173a653984376929672635287a153719731873184a092a032a03270a9408193a9839783a2735273a073807391439043a07287a175a1a471a3716371537143717031)) = box27686_22_gram1807_run0 := by decide +kernel

private def box27686_22_gram1807_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1807_run0.bind (run row27686Orientation.signs 11 0x85628261862186b996b861a586738573827352732173))).map Grid.toRows)
private def box27686_22_gram1807_run32 : Option (Grid 12) := box27686_22_gram1807_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1807_run32_eq : (box27686_22_gram1807_run0.bind (run row27686Orientation.signs 11 0x85628261862186b996b861a586738573827352732173)) = box27686_22_gram1807_run32 := by decide +kernel

private theorem box27686_22_gram1807_run : box27686_22_gram1806_left.bind (run row27686Orientation.signs 43 0x85628261862186b996b861a586738573827352732173a653984376929672635287a153719731873184a092a032a03270a9408193a9839783a2735273a073807391439043a07287a175a1a471a3716371537143717031) = box27686_22_gram1807_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x85628261862186b996b861a586738573827352732173a653984376929672635287a153719731873184a092a032a03270a9408193a9839783a2735273a073807391439043a07287a175a1a471a3716371537143717031 box27686_22_gram1807_run0_eq (box27686_22_gram1807_run32_eq)

def box27686_22_gram1807 : Tree 12 := .close 43 0x85628261862186b996b861a586738573827352732173a653984376929672635287a153719731873184a092a032a03270a9408193a9839783a2735273a073807391439043a07287a175a1a471a3716371537143717031
private theorem box27686_22_gram1807_checked : box27686_22_gram1807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1806_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1807_run (by decide +kernel)

private def box27686_22_gram1808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1806_right.bind (run row27686Orientation.signs 32 0x805385628261862186b996b86175867385738273527361732173984376929672635287a15371973184a092a03270a94043a732a78193a983a2735273a073807391439043a07275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_22_gram1808_run0 : Option (Grid 12) := box27686_22_gram1808_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1808_run0_eq : (box27686_22_gram1806_right.bind (run row27686Orientation.signs 32 0x805385628261862186b996b86175867385738273527361732173984376929672635287a15371973184a092a03270a94043a732a78193a983a2735273a073807391439043a07275a1a471a3716371537143717031)) = box27686_22_gram1808_run0 := by decide +kernel

private def box27686_22_gram1808_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1808_run0.bind (run row27686Orientation.signs 10 0x805385628261862186b996b86175867385738273))).map Grid.toRows)
private def box27686_22_gram1808_run32 : Option (Grid 12) := box27686_22_gram1808_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1808_run32_eq : (box27686_22_gram1808_run0.bind (run row27686Orientation.signs 10 0x805385628261862186b996b86175867385738273)) = box27686_22_gram1808_run32 := by decide +kernel

private theorem box27686_22_gram1808_run : box27686_22_gram1806_right.bind (run row27686Orientation.signs 42 0x805385628261862186b996b86175867385738273527361732173984376929672635287a15371973184a092a03270a94043a732a78193a983a2735273a073807391439043a07275a1a471a3716371537143717031) = box27686_22_gram1808_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x805385628261862186b996b86175867385738273527361732173984376929672635287a15371973184a092a03270a94043a732a78193a983a2735273a073807391439043a07275a1a471a3716371537143717031 box27686_22_gram1808_run0_eq (box27686_22_gram1808_run32_eq)

def box27686_22_gram1808 : Tree 12 := .close 42 0x805385628261862186b996b86175867385738273527361732173984376929672635287a15371973184a092a03270a94043a732a78193a983a2735273a073807391439043a07275a1a471a3716371537143717031
private theorem box27686_22_gram1808_checked : box27686_22_gram1808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1806_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1808_run (by decide +kernel)

def box27686_22_gram1806 : Tree 12 := .split 14 0x9783637287a1819376539143637240313270984043a78493a3717031 1 7 (-54017911914965) box27686_22_gram1807 box27686_22_gram1808
private theorem box27686_22_gram1806_checked : box27686_22_gram1806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1804_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1806_run box27686_22_gram1806_left_eq box27686_22_gram1806_right_eq box27686_22_gram1807_checked box27686_22_gram1808_checked

def box27686_22_gram1804 : Tree 12 := .split 10 0x98408073403184a743a787a387a175a1a471a371 3 7 (83602503931771) box27686_22_gram1805 box27686_22_gram1806
private theorem box27686_22_gram1804_checked : box27686_22_gram1804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1803_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1804_run box27686_22_gram1804_left_eq box27686_22_gram1804_right_eq box27686_22_gram1805_checked box27686_22_gram1806_checked

private def box27686_22_gram1809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1803_right.bind (run row27686Orientation.signs 12 0x9840807350735471403184a743a787a387a175a1a471a371))).map Grid.toRows)
private def box27686_22_gram1809_run0 : Option (Grid 12) := box27686_22_gram1809_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1809_run0_eq : (box27686_22_gram1803_right.bind (run row27686Orientation.signs 12 0x9840807350735471403184a743a787a387a175a1a471a371)) = box27686_22_gram1809_run0 := by decide +kernel

private theorem box27686_22_gram1809_run : box27686_22_gram1803_right.bind (run row27686Orientation.signs 12 0x9840807350735471403184a743a787a387a175a1a471a371) = box27686_22_gram1809_run0 :=
  box27686_22_gram1809_run0_eq

private def box27686_22_gram1809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1809_run0 0 0 3 7 (83602503931771) false).map Grid.toRows)
private def box27686_22_gram1809_left : Option (Grid 12) := box27686_22_gram1809_leftRows.map Grid.ofRows
private theorem box27686_22_gram1809_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1809_run0 0 0 3 7 (83602503931771) false = box27686_22_gram1809_left := by decide +kernel

private def box27686_22_gram1809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1809_run0 0 0 3 7 (83602503931771) true).map Grid.toRows)
private def box27686_22_gram1809_right : Option (Grid 12) := box27686_22_gram1809_rightRows.map Grid.ofRows
private theorem box27686_22_gram1809_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1809_run0 0 0 3 7 (83602503931771) true = box27686_22_gram1809_right := by decide +kernel

private def box27686_22_gram1810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1809_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6967561756072967186217621984061a576a2a62184a082a761a582738073a653635287a195719541973184938193a27352732173914390436372a051503140313270984084a743a732a787a384938073765390436372a072a371537143717031))).map Grid.toRows)
private def box27686_22_gram1810_run0 : Option (Grid 12) := box27686_22_gram1810_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1810_run0_eq : (box27686_22_gram1809_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6967561756072967186217621984061a576a2a62184a082a761a582738073a653635287a195719541973184938193a27352732173914390436372a051503140313270984084a743a732a787a384938073765390436372a072a371537143717031)) = box27686_22_gram1810_run0 := by decide +kernel

private def box27686_22_gram1810_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1810_run0.bind (run row27686Orientation.signs 22 0x70627681608186b996b898b6967561756072967186217621984061a576a2a62184a082a761a582738073a653))).map Grid.toRows)
private def box27686_22_gram1810_run32 : Option (Grid 12) := box27686_22_gram1810_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1810_run32_eq : (box27686_22_gram1810_run0.bind (run row27686Orientation.signs 22 0x70627681608186b996b898b6967561756072967186217621984061a576a2a62184a082a761a582738073a653)) = box27686_22_gram1810_run32 := by decide +kernel

private theorem box27686_22_gram1810_run : box27686_22_gram1809_left.bind (run row27686Orientation.signs 54 0x70627681608186b996b898b6967561756072967186217621984061a576a2a62184a082a761a582738073a653635287a195719541973184938193a27352732173914390436372a051503140313270984084a743a732a787a384938073765390436372a072a371537143717031) = box27686_22_gram1810_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x70627681608186b996b898b6967561756072967186217621984061a576a2a62184a082a761a582738073a653635287a195719541973184938193a27352732173914390436372a051503140313270984084a743a732a787a384938073765390436372a072a371537143717031 box27686_22_gram1810_run0_eq (box27686_22_gram1810_run32_eq)

def box27686_22_gram1810 : Tree 12 := .close 54 0x70627681608186b996b898b6967561756072967186217621984061a576a2a62184a082a761a582738073a653635287a195719541973184938193a27352732173914390436372a051503140313270984084a743a732a787a384938073765390436372a072a371537143717031
private theorem box27686_22_gram1810_checked : box27686_22_gram1810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1809_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1810_run (by decide +kernel)

private def box27686_22_gram1811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1809_right.bind (run row27686Orientation.signs 32 0x409898b680a2967182618621762186b9967561757621984061a5a653765363529571973184a0213084938193a273827352738073914390436372403198a03270a94043a732a787a3a0738073a072a37153717031))).map Grid.toRows)
private def box27686_22_gram1811_run0 : Option (Grid 12) := box27686_22_gram1811_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1811_run0_eq : (box27686_22_gram1809_right.bind (run row27686Orientation.signs 32 0x409898b680a2967182618621762186b9967561757621984061a5a653765363529571973184a0213084938193a273827352738073914390436372403198a03270a94043a732a787a3a0738073a072a37153717031)) = box27686_22_gram1811_run0 := by decide +kernel

private def box27686_22_gram1811_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1811_run0.bind (run row27686Orientation.signs 10 0x409898b680a2967182618621762186b996756175))).map Grid.toRows)
private def box27686_22_gram1811_run32 : Option (Grid 12) := box27686_22_gram1811_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1811_run32_eq : (box27686_22_gram1811_run0.bind (run row27686Orientation.signs 10 0x409898b680a2967182618621762186b996756175)) = box27686_22_gram1811_run32 := by decide +kernel

private theorem box27686_22_gram1811_run : box27686_22_gram1809_right.bind (run row27686Orientation.signs 42 0x409898b680a2967182618621762186b9967561757621984061a5a653765363529571973184a0213084938193a273827352738073914390436372403198a03270a94043a732a787a3a0738073a072a37153717031) = box27686_22_gram1811_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x409898b680a2967182618621762186b9967561757621984061a5a653765363529571973184a0213084938193a273827352738073914390436372403198a03270a94043a732a787a3a0738073a072a37153717031 box27686_22_gram1811_run0_eq (box27686_22_gram1811_run32_eq)

def box27686_22_gram1811 : Tree 12 := .close 42 0x409898b680a2967182618621762186b9967561757621984061a5a653765363529571973184a0213084938193a273827352738073914390436372403198a03270a94043a732a787a3a0738073a072a37153717031
private theorem box27686_22_gram1811_checked : box27686_22_gram1811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1809_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1811_run (by decide +kernel)

def box27686_22_gram1809 : Tree 12 := .split 12 0x9840807350735471403184a743a787a387a175a1a471a371 3 7 (83602503931771) box27686_22_gram1810 box27686_22_gram1811
private theorem box27686_22_gram1809_checked : box27686_22_gram1809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1803_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1809_run box27686_22_gram1809_left_eq box27686_22_gram1809_right_eq box27686_22_gram1810_checked box27686_22_gram1811_checked

def box27686_22_gram1803 : Tree 12 := .split 0 0x0 1 10 (128174959840615) box27686_22_gram1804 box27686_22_gram1809
private theorem box27686_22_gram1803_checked : box27686_22_gram1803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1793_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1803_run box27686_22_gram1803_left_eq box27686_22_gram1803_right_eq box27686_22_gram1804_checked box27686_22_gram1809_checked

def box27686_22_gram1793 : Tree 12 := .split 3 0x923032707031 1 7 (-59722300216938) box27686_22_gram1794 box27686_22_gram1803
theorem box27686_22_gram1793_checked : box27686_22_gram1793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1777_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1793_run box27686_22_gram1793_left_eq box27686_22_gram1793_right_eq box27686_22_gram1794_checked box27686_22_gram1803_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
