# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s empirical recurrence for the two-defect strip in OEIS A229696

## Original statement

    For each positive integer $n$, let $a(n)$ count the $3\times n$ arrays of colours $0,1,2$ with exactly two monochromatic bonds and with colours introduced in the order $0,1,2$ when read row by row from left to right, starting with the top row. Equivalently, each occurrence of a colour has an earlier occurrence of each smaller colour. A colouring may use fewer than three colours. A bond joins $(i,j)$ to $(i,j+1)$ or $(i,j+1)$ to $(i+1,j)$ whenever both cells lie in the array. The conjectural recurrence recorded by Hardin holds over the integers for every $n\ge 11$.
    
    $$a(n)=15a(n-1)-81a(n-2)+185a(n-3)-162a(n-4)+60a(n-5)-8a(n-6).$$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229696 (2013). OEIS A229696, FORMULA, the line beginning “Empirical”. NAME specifies the arrays. The first number in OFFSET gives the starting index 1.

## Definitions and assumptions

    The sequence starts at $n=1$. The asserted range of the recurrence is $n\ge 11$.
