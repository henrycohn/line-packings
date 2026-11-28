module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case24343 : FaceCase 12 Order12.bounds tab12 where
  index := 24343
  code := ⟨"12 bcd,adef,afgh,aijeb,bdjk,bgc,cfJKh,cgl,dlj,diGe,eGL,hKi",12,0x850000084012140004040410401444145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x20c23,0x53271bd1028,0x1d233,0x4d6d0935638,0x31443,0x39843,0x2da53,0x35e53,0x4a063,0x22463,0x4d273,0x46673,0xa36484,0x9b2a94,0x75aac4,0xa5ded4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 2⟩,
    .sector ⟨8, [6, 18, 20, 2], 2⟩,
    .sector ⟨12, [4, 10, 19, 21, 14], 3⟩,
    .sector ⟨12, [19, 21, 14, 4, 10], 1⟩,
    .sector ⟨22, [21, 16, 14], 1⟩,
    .fan ⟨2,0,6,8⟩,
    .fan ⟨18,8,6,16⟩]
  tree := .box (.close 5 0xa094a984a0439043a062)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case24746 : FaceCase 12 Order12.bounds tab12 where
  index := 24746
  code := ⟨"12 bcd,adef,afgh,aijkb,blf,begc,cfKh,cgLi,dhLj,diLk,djG,eHIJ",12,0x2a0401081010040404040410411404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x22cf6d0c27,0x29023,0x1eac75d237,0x25633,0x31443,0x39843,0x2da53,0x35e53,0x4a063,0x52463,0x46673,0x4ea73,0x14cacec86,0x2f2a35696,0x42ee3,0x5a2f3,0x4af03,0x5a713]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 20, 2], 2⟩,
    .sector ⟨6, [0, 16, 18, 20, 2], 3⟩,
    .sector ⟨6, [18, 20, 2, 0, 16], 2⟩,
    .sector ⟨8, [2, 22, 10], 1⟩,
    .sector ⟨10, [2, 8, 12, 4], 2⟩,
    .sector ⟨14, [12, 23, 16, 4], 1⟩,
    .sector ⟨20, [18, 13, 6], 1⟩]
  tree := .box (.close 3 0xb69196a09610)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case24817 : FaceCase 12 Order12.bounds tab12 where
  index := 24817
  code := ⟨"12 bcd,adef,afghi,ajeb,bdIk,bgc,cfkh,cgkJ,cEl,dlH,eLhg,iKj",12,0x940000144008040021040410401444145,[0x228404,0xd2b40806,0x8c03,0x1c613,0x1aca14,0xb1bcce16,0x20c23,0xa651025,0x1d233,0x9ab5635,0x31443,0x39843,0x2093cdc46,0x2da53,0x35e53,0x1f2322256,0xa5e284,0x85aa94,0x3a8c3,0x55ed3,0x9de8e4,0xada4f4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14, 16], 2⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 3⟩,
    .sector ⟨16, [4, 9, 22], 1⟩,
    .sector ⟨20, [8, 23, 14, 12], 2⟩,
    .sector ⟨20, [8, 23, 14, 12], 3⟩,
    .fan ⟨6,8,2,0⟩]
  tree := .box (.close 2 0x76406420)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case24818 : FaceCase 12 Order12.bounds tab12 where
  index := 24818
  code := ⟨"12 bcd,adef,afghi,ajeb,bdIk,bgc,cfkh,cgkl,cJE,dLI,elhg,hkJ",12,0x610000144020040021040410401444145,[0x228404,0x34af54c0808,0x8c03,0x1c613,0x1aca14,0x2c514b4ce18,0x20c23,0xa651025,0x1d233,0x9ab5635,0x31443,0x39843,0x109d9c45,0x2da53,0x35e53,0xfbca255,0x446464,0x9c1274,0x3a8c3,0x55ed3,0x5a8e3,0x56ef3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14, 16], 2⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 3⟩,
    .sector ⟨16, [4, 19, 9], 2⟩,
    .sector ⟨20, [8, 22, 14, 12], 2⟩,
    .sector ⟨20, [8, 22, 14, 12], 3⟩,
    .fan ⟨6,8,2,0⟩]
  tree := .box (.close 2 0x76406420)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case24826 : FaceCase 12 Order12.bounds tab12 where
  index := 24826
  code := ⟨"12 bcd,adef,afghi,ajeb,bdIk,bgc,cflh,cglJ,cJEK,dHI,eIl,gkh",12,0x414000804028040021040410401444145,[0x228404,0x349f7ac0808,0x8c03,0x1c613,0x1aca14,0x2c69674ce18,0x20c23,0x14cb51026,0x1d233,0x135bb5636,0x31443,0x39843,0x84dc44,0x2da53,0x35e53,0x7ca254,0x446464,0x9c1274,0x52283,0x42a93,0x3acc3,0x5ded3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 1⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 4⟩,
    .sector ⟨4, [10, 12, 14, 16, 0], 2⟩,
    .sector ⟨4, [10, 12, 14, 16, 0], 3⟩,
    .sector ⟨4, [12, 14, 16, 0, 10], 2⟩,
    .sector ⟨6, [0, 18, 8, 2], 1⟩,
    .sector ⟨6, [18, 8, 2, 0], 2⟩,
    .sector ⟨8, [2, 6, 17, 20], 2⟩,
    .sector ⟨14, [12, 22, 19, 4], 2⟩]
  tree := .box (.close 5 0x95109586957690819531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case24838 : FaceCase 12 Order12.bounds tab12 where
  index := 24838
  code := ⟨"12 bcd,adef,afghi,ajeb,bdjG,bkc,cEh,cgli,chlj,dilKe,fLJ,hKji",12,0x950002010010140401040408401444145,[0x228404,0x6940805,0x8c03,0x1c613,0x1aca14,0x58cce15,0x20c23,0x2a977b5027,0x1d233,0x258eb55637,0x1899d1446,0x39843,0x41c43,0x175921a56,0x35e53,0x3e253,0x22463,0x4d273,0x42ce3,0x5e2f3,0x4ad03,0x5e713,0x56d23,0x5e933]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 2⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 4⟩,
    .sector ⟨4, [10, 12, 14, 16, 0], 3⟩,
    .sector ⟨12, [4, 9, 14], 1⟩,
    .sector ⟨18, [6, 16, 22, 21, 8], 2⟩,
    .sector ⟨18, [6, 16, 22, 21, 8], 3⟩,
    .sector ⟨18, [16, 22, 21, 8, 6], 3⟩,
    .sector ⟨18, [22, 21, 8, 6, 16], 2⟩,
    .sector ⟨20, [10, 23, 19], 1⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨14,22,16,4⟩,
    .fan ⟨14,16,4,12⟩]
  tree := .box (.close 5 0xb254b5a3b54354828460)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case24857 : FaceCase 12 Order12.bounds tab12 where
  index := 24857
  code := ⟨"12 bcd,adef,afghi,ajeb,bdjIk,bgc,cflh,cglJ,cJEK,dHIe,eIl,gkh",12,0x414000804028140021040410401444145,[0x228404,0x349f7ac0808,0x8c03,0x1c613,0x1aca14,0x2c69674ce18,0x20c23,0x14cb51026,0x1d233,0x135bb5636,0x31443,0x39843,0x84dc44,0x2da53,0x35e53,0x7ca254,0x22463,0x4d273,0x52283,0x46483,0x4e093,0x42a93,0x3acc3,0x5ded3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 1⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 3⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 4⟩,
    .sector ⟨4, [10, 12, 14, 16, 0], 2⟩,
    .sector ⟨6, [0, 18, 8, 2], 1⟩,
    .sector ⟨8, [2, 6, 18, 17, 20], 3⟩,
    .sector ⟨18, [15, 17, 8, 6], 2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,2,6,18⟩]
  tree := .box (.close 5 0x90819051954195315470)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case24858 : FaceCase 12 Order12.bounds tab12 where
  index := 24858
  code := ⟨"12 bcd,adef,afghi,ajeb,bdjk,bgc,cflh,cglJ,cJK,dHIe,eIl,gkh",12,0x414000804028140001040410401444145,[0x228404,0x349f7ac0808,0x8c03,0x1c613,0x1aca14,0x2c69674ce18,0x20c23,0x14cb51026,0x1d233,0x135bb5636,0x31443,0x39843,0x84dc44,0x2da53,0x35e53,0x7ca254,0x22463,0x4d273,0xa46484,0x9c2a94,0x3acc3,0x5ded3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 1⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 3⟩,
    .sector ⟨18, [15, 17, 8, 6], 2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨12,14,4,10⟩]
  tree := .box (.close 3 0x504350415470)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case24863 : FaceCase 12 Order12.bounds tab12 where
  index := 24863
  code := ⟨"12 bcd,adef,afghi,ajeb,bdjkH,bgc,cfKh,cgEi,chl,dle,elG,ikj",12,0x540000084000140401048410401444145,[0x228404,0xd2b40806,0x8c03,0x1c613,0x1aca14,0xb1bcce16,0x20c23,0x532b78bd028,0x1d233,0x4ba16a35638,0x31443,0x39843,0x41c43,0x2da53,0x35e53,0x3e253,0x22463,0x4d273,0xa5a484,0x7b6884,0xab1c94,0x9dea94]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨8, [2, 6, 18, 20, 15], 4⟩,
    .sector ⟨8, [6, 18, 20, 15, 2], 3⟩,
    .fan ⟨12,14,4,10⟩]
  tree := .box (.close 1 0x7531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case24864 : FaceCase 12 Order12.bounds tab12 where
  index := 24864
  code := ⟨"12 bcd,adef,afghi,ajeb,bdjkH,bgc,cfKh,cgEi,chl,dlke,ejlG,ikj",12,0x540001084000140401048410401444145,[0x228404,0xd2b40806,0x8c03,0x1c613,0x1aca14,0xb1bcce16,0x20c23,0x532b78bd028,0x1d233,0x4ba16a35638,0x31443,0x39843,0x41c43,0x2da53,0x35e53,0x3e253,0x22463,0x4d273,0x52483,0x7b6884,0xab1c94,0x4ea93,0x52d23,0x5eb33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨8, [2, 6, 18, 20, 15], 4⟩,
    .sector ⟨8, [6, 18, 20, 15, 2], 3⟩,
    .fan ⟨12,14,4,10⟩]
  tree := .box (.close 1 0x7531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case24865 : FaceCase 12 Order12.bounds tab12 where
  index := 24865
  code := ⟨"12 bcd,adef,afghi,ajeb,bdjkH,blgc,cflh,cgE,ckj,die,eiL,fKg",12,0x805000404010140001048410401444145,[0x228404,0x6940805,0x8c03,0x1c613,0x1aca14,0x58cce15,0x20c23,0x55ab12bd028,0x1d233,0x4b890a5d638,0x31443,0x39843,0x2da53,0x35e53,0x22463,0x4d273,0xa42484,0xf6de885,0x15b31c95,0x9c6a94,0x32ca3,0x5dab3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨8, [2, 6, 18, 20, 15], 4⟩,
    .sector ⟨8, [6, 18, 20, 15, 2], 3⟩,
    .fan ⟨12,14,4,10⟩]
  tree := .box (.close 1 0x7531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case24866 : FaceCase 12 Order12.bounds tab12 where
  index := 24866
  code := ⟨"12 bcd,adef,afghi,ajeb,bdjkH,blgc,cflh,cgE,ckj,dike,ejiL,fKg",12,0x805001404010140001048410401444145,[0x228404,0x6940805,0x8c03,0x1c613,0x1aca14,0x58cce15,0x20c23,0x55ab12bd028,0x1d233,0x4b890a5d638,0x31443,0x39843,0x2da53,0x35e53,0x22463,0x4d273,0x52483,0xf6de885,0x15b31c95,0x4ea93,0x32ca3,0x5dab3,0x4a903,0x56713]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨8, [2, 6, 18, 20, 15], 4⟩,
    .sector ⟨8, [6, 18, 20, 15, 2], 3⟩,
    .fan ⟨12,14,4,10⟩]
  tree := .box (.close 1 0x7531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
