module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2328
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2329
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2330
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2331
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0581

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a93120 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 62 Block2328.g93120 ⟨a93119, trivial, trivial, trivial, trivial, trivial, a93118, trivial⟩

theorem a93121 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2328.g93121 ⟨a93120, a93115, a93113, a93112, trivial⟩

theorem a93122 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2328.g93122 ⟨trivial, trivial, trivial⟩

theorem a93123 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2328.g93123 ⟨trivial, trivial, trivial⟩

theorem a93124 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2328.g93124 ⟨trivial, a93123, trivial⟩

theorem a93125 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2328.g93125 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93126 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2328.g93126 ⟨a93125, a93124, trivial, a93122, trivial⟩

theorem a93127 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2328.g93127 ⟨trivial, a93126, trivial⟩

theorem a93128 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2328.g93128 ⟨trivial, a93127, trivial⟩

theorem a93129 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2328.g93129 ⟨trivial, trivial, trivial⟩

theorem a93130 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2328.g93130 ⟨trivial, trivial, trivial, trivial⟩

theorem a93131 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2328.g93131 ⟨trivial, trivial, trivial, trivial⟩

theorem a93132 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2328.g93132 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a93131, trivial⟩

theorem a93133 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2328.g93133 ⟨a93132, a93130, a93129, trivial⟩

theorem a93134 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2328.g93134 ⟨trivial, a93133, trivial⟩

theorem a93135 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2328.g93135 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93136 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2328.g93136 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93137 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2328.g93137 ⟨trivial, a93136, trivial⟩

theorem a93138 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2328.g93138 ⟨trivial, a93137, trivial⟩

theorem a93139 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2328.g93139 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93140 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2328.g93140 ⟨trivial, a93139, trivial⟩

theorem a93141 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 158 Block2328.g93141 ⟨trivial, a93140, a93138, trivial, trivial, trivial, trivial, a93135, trivial⟩

theorem a93142 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2328.g93142 ⟨a93141, a93134, a93128, trivial, trivial, trivial, a93121, trivial⟩

theorem a93143 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2328.g93143 ⟨a93142, a93111, a93092, trivial⟩

theorem a93144 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2328.g93144 ⟨trivial, trivial, trivial⟩

theorem a93145 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2328.g93145 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93146 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2328.g93146 ⟨a93145, a93144, trivial, trivial⟩

theorem a93147 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2328.g93147 ⟨trivial, a93146, trivial⟩

theorem a93148 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2328.g93148 ⟨a93147, a93143, trivial⟩

theorem a93149 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2328.g93149 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93150 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2328.g93150 ⟨a93149, trivial, trivial, trivial⟩

theorem a93151 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2328.g93151 ⟨trivial, trivial, trivial, trivial⟩

theorem a93152 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2328.g93152 ⟨trivial, a93151, trivial⟩

theorem a93153 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2328.g93153 ⟨trivial, a93152, trivial, trivial, trivial⟩

theorem a93154 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2328.g93154 ⟨trivial, trivial, a93153, trivial⟩

theorem a93155 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2328.g93155 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93156 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2328.g93156 ⟨trivial, trivial, trivial, trivial⟩

theorem a93157 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2328.g93157 ⟨trivial, trivial, trivial, trivial⟩

theorem a93158 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2328.g93158 ⟨trivial, a93157, trivial⟩

theorem a93159 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 174 Block2328.g93159 ⟨trivial, a93158, trivial, a93156, trivial, trivial, trivial, a93155, trivial⟩

theorem a93160 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2329.g93160 ⟨a93159, a93154, a93150, trivial⟩

theorem a93161 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2329.g93161 ⟨trivial, trivial, trivial⟩

theorem a93162 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2329.g93162 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93163 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2329.g93163 ⟨a93162, trivial, trivial, trivial⟩

theorem a93164 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2329.g93164 ⟨trivial, trivial, trivial, trivial⟩

theorem a93165 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2329.g93165 ⟨trivial, trivial, trivial, trivial⟩

theorem a93166 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2329.g93166 ⟨trivial, a93165, trivial⟩

theorem a93167 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2329.g93167 ⟨trivial, a93166, a93164, trivial⟩

theorem a93168 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2329.g93168 ⟨trivial, trivial, trivial⟩

theorem a93169 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2329.g93169 ⟨trivial, trivial, trivial⟩

theorem a93170 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2329.g93170 ⟨trivial, trivial, trivial, trivial⟩

theorem a93171 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2329.g93171 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a93170, trivial⟩

theorem a93172 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2329.g93172 ⟨a93171, a93169, a93168, trivial⟩

theorem a93173 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2329.g93173 ⟨trivial, a93172, trivial⟩

theorem a93174 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2329.g93174 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93175 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2329.g93175 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93176 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2329.g93176 ⟨trivial, a93175, trivial⟩

theorem a93177 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2329.g93177 ⟨trivial, a93176, trivial, trivial, trivial, trivial, trivial, a93174, trivial⟩

theorem a93178 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2329.g93178 ⟨a93177, a93173, a93167, a93163, trivial⟩

theorem a93179 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2329.g93179 ⟨trivial, a93178, trivial⟩

theorem a93180 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2329.g93180 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93181 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2329.g93181 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93182 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2329.g93182 ⟨trivial, a93181, trivial⟩

theorem a93183 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2329.g93183 ⟨trivial, a93182, trivial, trivial, trivial, trivial⟩

theorem a93184 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2329.g93184 ⟨trivial, a93183, trivial⟩

theorem a93185 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2329.g93185 ⟨trivial, a93184, trivial, trivial, trivial, trivial, a93180, trivial⟩

theorem a93186 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2329.g93186 ⟨a93185, a93179, a93161, trivial, trivial, a93160, trivial⟩

theorem a93187 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2329.g93187 ⟨a93186, a93148, a93084, trivial⟩

theorem a93188 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2329.g93188 ⟨trivial, trivial, trivial, trivial⟩

theorem a93189 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2329.g93189 ⟨trivial, a93188, trivial⟩

theorem a93190 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2329.g93190 ⟨trivial, trivial, trivial⟩

theorem a93191 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2329.g93191 ⟨trivial, a93190, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93192 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2329.g93192 ⟨a93191, a93189, trivial, trivial⟩

theorem a93193 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2329.g93193 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93194 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2329.g93194 ⟨a93193, trivial, trivial, trivial⟩

theorem a93195 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2329.g93195 ⟨trivial, a93194, trivial⟩

theorem a93196 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2329.g93196 ⟨trivial, a93195, trivial, trivial⟩

theorem a93197 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2329.g93197 ⟨trivial, trivial, trivial, trivial⟩

theorem a93198 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2329.g93198 ⟨trivial, trivial, trivial, trivial⟩

theorem a93199 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2329.g93199 ⟨trivial, a93198, trivial⟩

theorem a93200 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2330.g93200 ⟨trivial, a93199, trivial, trivial, trivial⟩

theorem a93201 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2330.g93201 ⟨trivial, a93200, trivial⟩

theorem a93202 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2330.g93202 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93203 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2330.g93203 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a93202, trivial⟩

theorem a93204 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2330.g93204 ⟨a93203, a93201, a93197, trivial⟩

theorem a93205 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2330.g93205 ⟨trivial, a93204, trivial⟩

theorem a93206 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2330.g93206 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93207 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2330.g93207 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93208 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2330.g93208 ⟨trivial, a93207, trivial⟩

theorem a93209 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2330.g93209 ⟨trivial, a93208, trivial, trivial, trivial, trivial, trivial, a93206, trivial⟩

theorem a93210 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2330.g93210 ⟨a93209, a93205, a93196, a93192, trivial⟩

theorem a93211 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 3, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2330.g93211 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93212 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2330.g93212 ⟨a93211, trivial, trivial, trivial⟩

theorem a93213 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2330.g93213 ⟨trivial, a93212, trivial⟩

theorem a93214 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2330.g93214 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93215 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2330.g93215 ⟨a93214, a93213, trivial, trivial, trivial⟩

theorem a93216 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2330.g93216 ⟨trivial, trivial, trivial, trivial⟩

theorem a93217 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2330.g93217 ⟨trivial, trivial, trivial, trivial⟩

theorem a93218 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2330.g93218 ⟨trivial, a93217, trivial⟩

theorem a93219 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2330.g93219 ⟨trivial, a93218, trivial, trivial⟩

theorem a93220 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2330.g93220 ⟨trivial, a93219, trivial⟩

theorem a93221 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 3, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2330.g93221 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93222 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2330.g93222 ⟨a93221, trivial, trivial, trivial⟩

theorem a93223 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2330.g93223 ⟨trivial, a93222, trivial⟩

theorem a93224 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2330.g93224 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93225 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2330.g93225 ⟨a93224, a93223, a93220, a93216, trivial⟩

theorem a93226 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2330.g93226 ⟨trivial, a93225, trivial⟩

theorem a93227 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2330.g93227 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93228 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2330.g93228 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93229 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2330.g93229 ⟨trivial, a93228, trivial⟩

theorem a93230 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2330.g93230 ⟨trivial, a93229, trivial, trivial, trivial, trivial, a93227, trivial⟩

theorem a93231 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2330.g93231 ⟨a93230, a93226, trivial, a93215, trivial⟩

theorem a93232 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2330.g93232 ⟨trivial, a93231, trivial⟩

theorem a93233 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2330.g93233 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93234 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2330.g93234 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93235 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2330.g93235 ⟨trivial, a93234, trivial⟩

theorem a93236 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2330.g93236 ⟨trivial, a93235, trivial, trivial, a93233, trivial⟩

theorem a93237 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2330.g93237 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93238 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2330.g93238 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93239 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2330.g93239 ⟨trivial, a93238, trivial⟩

theorem a93240 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2331.g93240 ⟨trivial, a93239, trivial, trivial, a93237, trivial⟩

theorem a93241 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2331.g93241 ⟨trivial, a93240, trivial⟩

theorem a93242 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2331.g93242 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93243 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2331.g93243 ⟨a93242, a93241, trivial, trivial, trivial, trivial, a93236, trivial⟩

theorem a93244 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2331.g93244 ⟨a93243, a93232, trivial, trivial, a93210, trivial⟩

theorem a93245 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2331.g93245 ⟨a93244, a93187, trivial⟩

theorem a93246 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2331.g93246 ⟨a93245, trivial⟩

theorem a93247 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2331.g93247 ⟨a93246, a93069, trivial⟩

theorem a93248 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2331.g93248 ⟨trivial, trivial, trivial⟩

theorem a93249 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2331.g93249 ⟨trivial, trivial, trivial, trivial⟩

theorem a93250 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2331.g93250 ⟨a93249, trivial, trivial⟩

theorem a93251 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2331.g93251 ⟨trivial, trivial, trivial, trivial⟩

theorem a93252 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 0, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2331.g93252 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93253 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2331.g93253 ⟨a93252, a93251, trivial, trivial⟩

theorem a93254 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2331.g93254 ⟨trivial, a93253, trivial⟩

theorem a93255 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 2, 0, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2331.g93255 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93256 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 0, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2331.g93256 ⟨trivial, a93255, trivial⟩

theorem a93257 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2331.g93257 ⟨trivial, a93256, trivial, trivial, trivial, trivial, trivial⟩

theorem a93258 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2331.g93258 ⟨a93257, a93254, trivial, trivial, trivial, trivial⟩

theorem a93259 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2331.g93259 ⟨a93258, a93250, a93248, trivial⟩

theorem a93260 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2331.g93260 ⟨trivial, trivial, trivial⟩

theorem a93261 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2331.g93261 ⟨trivial, trivial, trivial, trivial⟩

theorem a93262 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2331.g93262 ⟨trivial, a93261, trivial⟩

theorem a93263 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2331.g93263 ⟨trivial, a93262, trivial⟩

theorem a93264 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2331.g93264 ⟨trivial, trivial, trivial⟩

theorem a93265 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2331.g93265 ⟨trivial, a93264, trivial⟩

theorem a93266 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2331.g93266 ⟨trivial, a93265, trivial⟩

theorem a93267 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2331.g93267 ⟨trivial, trivial, trivial, trivial⟩

theorem a93268 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2331.g93268 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a93267, trivial⟩

theorem a93269 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2331.g93269 ⟨a93268, a93266, trivial, trivial, trivial, a93263, trivial⟩

theorem a93270 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2331.g93270 ⟨a93269, a93260, trivial, trivial⟩

theorem a93271 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2331.g93271 ⟨trivial, trivial, trivial⟩

theorem a93272 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2331.g93272 ⟨trivial, a93271, trivial⟩

theorem a93273 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2331.g93273 ⟨trivial, a93272, trivial⟩

theorem a93274 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2331.g93274 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93275 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2331.g93275 ⟨a93274, trivial, trivial, trivial⟩

theorem a93276 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2331.g93276 ⟨trivial, trivial, trivial⟩

theorem a93277 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2331.g93277 ⟨trivial, a93276, trivial⟩

theorem a93278 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2331.g93278 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93279 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2331.g93279 ⟨a93278, a93277, trivial, trivial, trivial, a93275, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
