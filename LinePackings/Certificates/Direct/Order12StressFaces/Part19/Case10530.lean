module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Box10

/-! # Ordered-face row 10530

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree10530 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box10530_0) (.split (206004498580110) (box10530_1) (box10530_2))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box10530_3) (box10530_4)) (.split (207851678114774) (box10530_5) (box10530_6))) (.split (208959985835573) (.split (208590549928640) (box10530_7) (box10530_8)) (.split (209329421742506) (box10530_9) (box10530_10))))

theorem tree10530_checked : tree10530.withAngles row10530Pattern row10530Orientation.signs row10530Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10530_0_checked (CoherenceTree.withAngles_split_of box10530_1_checked box10530_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10530_3_checked box10530_4_checked) (CoherenceTree.withAngles_split_of box10530_5_checked box10530_6_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10530_7_checked box10530_8_checked) (CoherenceTree.withAngles_split_of box10530_9_checked box10530_10_checked))))

def case10530 : FaceCase 12 Order12.bounds tab12 where
  index := 10530
  code := ⟨"12 bcd,ade,afg,ahib,bijk,ckl,cIJ,dJL,dLGe,eGHk,ejf,fHI",12,0xa100101400a100214001000401004145,[0x8aa20406,0xce9b0806,0x8c03,0x1c613,0x69aaca16,0xad93ce16,0x440c24,0x3c5234,0xc8d9445,0xbbc1a55,0x85dc64,0x7da274,0x936084,0x52483,0x8b2694,0x4ea93,0x167ca8a5,0x159baeb5]⟩
  orientation := row10530Orientation
  cuts := row10530Cuts
  tree := tree10530
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree10530_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
