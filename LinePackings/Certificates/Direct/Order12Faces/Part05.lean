module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case7597 : FaceCase 12 Order12.bounds tab12 where
  index := 7597
  code := ⟨"12 bcd,ade,afg,aghib,bjkf,cel,chd,dglJ,dJK,eHI,eIl,fkh",12,0x411000804028100004041001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x449f7ac0c28,0x3c69674d238,0xc759445,0xbbbda55,0x39863,0x84dc64,0x35e73,0x7ca274,0xa46484,0x55a884,0xadd694,0x9c2a94]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [0, 12, 14, 16, 2], 2⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 3⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 2⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 3⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 1⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 2⟩,
    .sector ⟨6, [16, 2, 0, 12, 14], 1⟩,
    .sector ⟨8, [2, 18, 20, 10], 1⟩,
    .sector ⟨8, [2, 18, 20, 10], 2⟩,
    .sector ⟨14, [12, 22, 19, 6], 2⟩,
    .sector ⟨16, [6, 19, 21], 2⟩,
    .sector ⟨22, [20, 14, 10], 1⟩]
  tree := .box (.close 9 0x80a1a071a761a798a698a697a073a981a631)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case7605 : FaceCase 12 Order12.bounds tab12 where
  index := 7605
  code := ⟨"12 bcd,ade,afg,aghib,bjkf,celI,cJhd,dgJK,dLF,eGHk,ejHl,fkI",12,0x48100120400a100084041001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x449a55c0c28,0x3c54464d238,0x39863,0x10bd5c65,0x35e73,0xfa5a275,0x52483,0x55a884,0xadd694,0x4ea93,0x46ca3,0x5e0b3,0x3a6c3,0x49ed3,0x566e3,0x4a8f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [12, 14, 16, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 1⟩,
    .sector ⟨8, [18, 20, 10, 2], 2⟩,
    .sector ⟨10, [8, 22, 17, 4], 2⟩,
    .sector ⟨20, [18, 15, 22, 8], 2⟩,
    .fan ⟨14,6,12,19⟩,
    .fan ⟨20,8,18,15⟩]
  tree := .box (.close 3 0xb98598749863)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case7610 : FaceCase 12 Order12.bounds tab12 where
  index := 7610
  code := ⟨"12 bcd,ade,afg,aghib,bjkf,celI,cJhd,dgLi,dhLF,eGk,ejl,fkHI",12,0x4a1001004002100484041001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x449a55c0c28,0x3c54464d238,0x39863,0x41c63,0x35e73,0x3e273,0x52483,0x55a884,0xadd694,0x4ea93,0x46ca3,0x5e0b3,0xebd66c5,0x12a59ed5,0x42ee3,0x5a2f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 2⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 2⟩,
    .sector ⟨6, [16, 2, 0, 12, 14], 1⟩,
    .sector ⟨8, [2, 18, 20, 10], 3⟩,
    .sector ⟨12, [4, 19, 14, 6], 2⟩,
    .fan ⟨22,15,17,10⟩]
  tree := .box (.close 3 0x108551722170)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case7765 : FaceCase 12 Order12.bounds tab12 where
  index := 7765
  code := ⟨"12 bcd,ade,afg,aghib,bjklf,ceI,cJd,dJK,dLF,eGHk,ejHl,ekI",12,0x48040120400a100084001001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x449a55c0c28,0x3c54464d238,0x74d864,0x10bd5c65,0x6c9e74,0xfa5a275,0x52483,0x5a883,0x546c84,0xbc1694,0x4ea93,0x56e93,0x566e3,0x4a8f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [16, 2, 0, 12, 14], 1⟩,
    .sector ⟨8, [2, 18, 20, 22, 10], 4⟩]
  tree := .box (.close 1 0x8051)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case7767 : FaceCase 12 Order12.bounds tab12 where
  index := 7767
  code := ⟨"12 bcd,ade,afg,aghib,bjklf,ceI,cJhd,dgJK,dLF,eGHk,ejHl,ekI",12,0x48040120400a100084041001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x449a55c0c28,0x3c54464d238,0x39863,0x10bd5c65,0x35e73,0xfa5a275,0x52483,0x5a883,0x546c84,0xbc1694,0x4ea93,0x56e93,0x3a6c3,0x49ed3,0x566e3,0x4a8f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨8, [2, 18, 20, 22, 10], 1⟩,
    .sector ⟨8, [2, 18, 20, 22, 10], 4⟩,
    .sector ⟨8, [18, 20, 22, 10, 2], 3⟩,
    .sector ⟨16, [6, 23, 11], 2⟩,
    .fan ⟨14,6,12,19⟩]
  tree := .box (.close 1 0x9531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case7768 : FaceCase 12 Order12.bounds tab12 where
  index := 7768
  code := ⟨"12 bcd,ade,afg,aghib,bjklf,ceI,cJhd,dgK,dLF,eGk,ejHl,ekI",12,0x480401204002100084041001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x449a55c0c28,0x3c54464d238,0x39863,0x10bd5c65,0x35e73,0xfa5a275,0x52483,0x5a883,0x546c84,0xbc1694,0x4ea93,0x56e93,0x7566c4,0x951ed4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [16, 2, 0, 12, 14], 1⟩,
    .sector ⟨8, [2, 18, 20, 22, 10], 4⟩]
  tree := .box (.close 1 0x8051)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case7774 : FaceCase 12 Order12.bounds tab12 where
  index := 7774
  code := ⟨"12 bcd,ade,afg,aghib,bjklf,celI,cJd,dJK,dLF,eGH,eHl,ekIf",12,0x48140020400a100084001001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x449a55c0c28,0x3c54464d238,0x74d864,0x10bd5c65,0x6c9e74,0xfa5a275,0xa3e484,0x5a883,0x2ac83,0x5d693,0x9baa94,0x56e93,0x46ca3,0x5e0b3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [16, 2, 0, 12, 14], 1⟩,
    .sector ⟨8, [2, 18, 20, 22, 10], 4⟩]
  tree := .box (.close 1 0x8051)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case7775 : FaceCase 12 Order12.bounds tab12 where
  index := 7775
  code := ⟨"12 bcd,ade,afg,aghib,bjklf,celI,cJd,dJK,dLF,eGHk,ejHl,ekIf",12,0x48140120400a100084001001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x449a55c0c28,0x3c54464d238,0x74d864,0x10bd5c65,0x6c9e74,0xfa5a275,0x52483,0x5a883,0x2ac83,0x5d693,0x4ea93,0x56e93,0x46ca3,0x5e0b3,0x566e3,0x4a8f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [16, 2, 0, 12, 14], 1⟩,
    .sector ⟨8, [2, 18, 20, 22, 10], 4⟩]
  tree := .box (.close 1 0x8051)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case7777 : FaceCase 12 Order12.bounds tab12 where
  index := 7777
  code := ⟨"12 bcd,ade,afg,aghib,bjklf,celI,cJhd,dgJK,dLF,eGH,eHl,ekIf",12,0x48140020400a100084041001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x449a55c0c28,0x3c54464d238,0x39863,0x10bd5c65,0x35e73,0xfa5a275,0xa3e484,0x5a883,0x2ac83,0x5d693,0x9baa94,0x56e93,0x46ca3,0x5e0b3,0x3a6c3,0x49ed3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨8, [2, 18, 20, 22, 10], 1⟩,
    .sector ⟨8, [2, 18, 20, 22, 10], 4⟩,
    .sector ⟨8, [18, 20, 22, 10, 2], 3⟩,
    .sector ⟨16, [6, 23, 11], 2⟩,
    .fan ⟨14,6,12,19⟩]
  tree := .box (.close 1 0x9531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case7779 : FaceCase 12 Order12.bounds tab12 where
  index := 7779
  code := ⟨"12 bcd,ade,afg,aghib,bjklf,celI,cJhd,dgK,dLF,eGk,ejHl,ekIf",12,0x481401204002100084041001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x449a55c0c28,0x3c54464d238,0x39863,0x10bd5c65,0x35e73,0xfa5a275,0x52483,0x5a883,0x2ac83,0x5d693,0x4ea93,0x56e93,0x46ca3,0x5e0b3,0x7566c4,0x951ed4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [16, 2, 0, 12, 14], 1⟩,
    .sector ⟨8, [2, 18, 20, 22, 10], 4⟩]
  tree := .box (.close 1 0x8051)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case7860 : FaceCase 12 Order12.bounds tab12 where
  index := 7860
  code := ⟨"12 bcd,ade,afg,ahb,bFij,cHEIk,ckl,dlF,eFKj,eiL,fIg,gJh",12,0x214000850010100090021000421004145,[0x229f7920408,0xceb30806,0x8c03,0x1c613,0x1a67672ca18,0xadbbce16,0x85b8c25,0x77a9235,0x651444,0x5d5a54,0x41683,0x4a083,0x2a293,0x46693,0x522a3,0x42ab3,0x169c68c5,0x1584aed5]⟩
  orientation := .unsigned
  cuts := [.sector ⟨10, [4, 15, 9, 17, 20], 2⟩,
    .sector ⟨10, [4, 15, 9, 17, 20], 3⟩,
    .sector ⟨10, [4, 15, 9, 17, 20], 4⟩,
    .sector ⟨12, [4, 20, 22], 2⟩,
    .sector ⟨12, [20, 22, 4], 1⟩,
    .sector ⟨14, [22, 11, 6], 1⟩,
    .sector ⟨16, [21, 18, 8, 11], 1⟩,
    .fan ⟨16,8,11,21⟩,
    .fan ⟨16,18,8,11⟩]
  tree := .box (.close 8 0x42bab4a9ba95b295a9849284a9549254)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case7962 : FaceCase 12 Order12.bounds tab12 where
  index := 7962
  code := ⟨"12 bcd,ade,afg,ahb,bGij,cjk,cEIlh,dgK,eGLj,eif,fLH,gIK",12,0x884000210010500210041008401004145,[0x8a920406,0x6730805,0x8c03,0x1c613,0x699aca16,0x56bce15,0x434abab8c28,0x3be8a231238,0x41a83,0x4a083,0x32293,0x46693,0x14bc24a5,0x138daab5,0x5a2c3,0x756cc4,0xbd1ed4,0x42ed3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨12, [4, 9, 17, 22, 14], 1⟩,
    .sector ⟨12, [4, 9, 17, 22, 14], 3⟩,
    .sector ⟨12, [9, 17, 22, 14, 4], 3⟩,
    .sector ⟨12, [22, 14, 4, 9, 17], 1⟩,
    .sector ⟨16, [23, 18, 8, 13], 1⟩,
    .sector ⟨18, [8, 16, 10], 2⟩,
    .sector ⟨20, [10, 23, 15], 1⟩,
    .sector ⟨20, [10, 23, 15], 2⟩,
    .fan ⟨16,8,13,23⟩,
    .fan ⟨16,18,8,13⟩]
  tree := .box (.close 7 0xb976976565b4b984b964976454b2)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
